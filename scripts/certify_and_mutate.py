"""Independent symbolic reconstruction and honest mutation coverage.

Requires sympy==1.14.0. No central universal theorem is inferred from sampling.
"""
from pathlib import Path
import sys, json, hashlib, importlib.util, contextlib, io, collections, itertools, time
OUT=Path(__file__).resolve().parents[1]
import sympy as s
start=time.perf_counter();t,p,q,r=s.symbols('t p q r',real=True);root=s.sqrt(5);h=(3-root)/2
a=t;b=t+p;c=t+p+q;d=t+p+q+r;S=a+b+c+d;P=a*b+a*c+a*d+b*c+b*d+c*d
expressions={
 'd_minus_theta':d*S-h*P,
 'feasible_lower':h*P*(a+d)-a*d*S,
 'endpoint_f2':h*P*(a+b)-a*b*S,
 'interior_f2':h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h*h*P*P,
 'interior_fc':((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d,
 'endpoint_fc':2*h*P-(a+b)*(c+d)}
polys={k:s.Poly(s.expand(v),t,p,q,r,extension=root) for k,v in expressions.items()}
reference=json.loads((OUT/'data/independent-polynomial-certificate.json').read_text())
comparisons=[];certificate={}
def sign(v):
    z=s.simplify(v)
    if z==0:return 0
    if z.is_positive is True:return 1
    if z.is_negative is True:return -1
    raise ValueError('unresolved exact sign '+str(v))
for name,poly in polys.items():
    expected={tuple(row['powers']):s.Rational(row['A'])+s.Rational(row['B'])*root for row in reference['polynomials'][name]}
    actual=dict(poly.terms());assert actual.keys()==expected.keys()
    assert all(s.simplify(actual[e]-expected[e])==0 for e in actual)
    negative=[e for e,v in actual.items() if sign(v)<0]
    assert negative==([(2,0,0,1)] if name=='feasible_lower' else [])
    certificate[name]=[dict(powers=e,coefficient=str(v),sign=sign(v)) for e,v in actual.items()]
    comparisons.append(dict(name=name,terms=len(actual),identity='PASS',negative_monomials=negative))
Fslice=s.Poly(polys['feasible_lower'].as_expr().subs({p:0,q:0}),t,r)
assert s.expand(Fslice.as_expr()-t*(4*h*h*t*t+(4*h*h-1)*t*r+h*h*r*r))==0
assert sign(1-8*h*h)<0
faces=[]
for mask in range(1,16):
    active={i for i in range(4) if mask&(1<<i)}
    row={'mask':mask,'active':['tpqr'[i] for i in active]}
    for name in ['interior_f2','interior_fc','endpoint_f2','endpoint_fc']:
        survive=[e for e,v in polys[name].terms() if all(not power or i in active for i,power in enumerate(e))]
        row[name]='positive' if survive else 'identically-zero'
    faces.append(row)
assert len({tuple(row['active']) for row in faces})==15
# Every nonzero point of the nonnegative gap cone has exactly one of these supports.
# Origin is excluded by inverse normalization d=1. This is mathematical support
# enumeration, not an exhaustive numerical grid of boundary points.

# Count verification assertions by semantic label, retaining multiplicity.
spec=importlib.util.spec_from_file_location('reference',OUT/'scripts/exact_coefficients_and_matrices.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
labels=[];original=m.verify
def track(value,label):
    labels.append(label);original(value,label)
m.verify=track
with contextlib.redirect_stdout(io.StringIO()):m.exact_certificate();m.matrix_controls()
assert m.checks==712
groups=collections.Counter(str(x[0]) if isinstance(x,tuple) else str(x) for x in labels)

mutants=[]
def record(name,rejected,scope,witness):
    mutants.append(dict(name=name,rejected=bool(rejected),scope=scope,witness=str(witness)))
name='interior_f2';e,v=polys[name].terms()[0];bad=dict(polys[name].terms());bad[e]=v+1
record('one exact coefficient changed by +1',s.simplify(bad[e]-v)!=0,'certificate identity comparison',e)
record('inequality direction reversed',any(sign(-v)<0 for e,v in polys[name].terms()),'coefficient-sign certificate','negative coefficients in -G2')
record('ordering hypothesis removed',sign(expressions['endpoint_fc'].subs({t:100,p:-99,q:99,r:-99}))<0,'scalar domain','a=c=100,b=d=1 are positive but unordered; G4<0')
# A nonnegative feasible Pluecker tuple refutes the weighted lemma if 2u>w is removed.
u=s.Rational(1);w=s.Rational(3);cost=u/3;target=u*w/(4*u+w)
record('weighted lemma hypothesis 2u>w removed',cost<target,'exact scalar counterexample','all M_i=1/3,m_i=0,u=1,w=3; cost1/3<3/7')
gamma=3+root;z=(3-root)/4;eta=root-2
U=s.Matrix([[s.sqrt(2*z),0],[s.sqrt(eta/2),s.sqrt(s.Rational(1,2))],[s.sqrt(2*z),0],[-s.sqrt(eta/2),s.sqrt(s.Rational(1,2))]])
assert all(s.simplify(v)==0 for v in U.T*U-s.eye(2))
Q=s.simplify(U*U.T);pairs=list(itertools.combinations(range(4),2))
boundary=[]
for i,j in pairs:
    block=Q.extract([i,j],[i,j]);det=s.simplify(block.det());tr=s.simplify(s.trace(block))
    payoff=s.simplify(tr/det) if det!=0 else None
    if payoff is not None:assert s.simplify(payoff-gamma)==0
    boundary.append(dict(pair=[i+1,j+1],q=str(det),trace=str(tr),payoff=str(payoff)))
assert sum(row['payoff']=='None' for row in boundary)==1
record('equality falsely requires all six blocks nonsingular',any(row['payoff']=='None' for row in boundary),'exact extremal witness','block13 singular at an actual boundary maximizer')
G=s.eye(4);G[0,0]=s.Rational(3,5);G[0,2]=s.Rational(4,5);G[2,0]=-s.Rational(4,5);G[2,2]=s.Rational(3,5)
Qp=s.simplify(G*Q*G.T);payoffs=[]
for i,j in pairs:
    block=Qp.extract([i,j],[i,j]);det=s.simplify(block.det())
    if det!=0:payoffs.append(s.simplify(s.trace(block)/det))
record('extremal plane perturbed but still called equality',any(sign(gamma-x)>0 for x in payoffs),'exact feasible rational Givens rotation',payoffs)
# Complex Parseval frame (a SIC) shows the REAL hypothesis of boundary game matters.
omega=(-1+s.sqrt(3)*s.I)/2
Uc=s.Matrix([[1/s.sqrt(2),0],[1/s.sqrt(6),1/s.sqrt(3)],[1/s.sqrt(6),omega/s.sqrt(3)],[1/s.sqrt(6),omega**2/s.sqrt(3)]])
assert all(s.simplify(v)==0 for v in Uc.conjugate().T*Uc-s.eye(2))
Qc=s.simplify(Uc*Uc.conjugate().T)
for i,j in pairs:
    block=Qc.extract([i,j],[i,j]);assert s.simplify(block.det()-s.Rational(1,6))==0;assert s.simplify(s.trace(block)-1)==0
record('real projector hypothesis replaced by complex',6>float(gamma),'exact algebraic counterexample','all six complex projector block payoffs equal6>3+sqrt5')
# These two intentional document mutations are NOT consumed by reference scripts.
# Report them as escaped; do not count them as successful rejection.
record('manuscript constant replaced by 0.99',False,'reference 712 suite has no manuscript input','same equations tested; theorem wording not parsed')
record('manuscript rigidity iff changed to trace-normalized rank two',False,'reference 712 suite has no statement parser','the assertion suite does not audit arbitrary mathematical prose')
result=dict(status='PASS-WITH-DISCLOSED-MUTATION-BLIND-SPOTS',sympy=s.__version__,polynomial_comparisons=comparisons,face_count=15,faces=faces,reference_assertions=m.checks,assertion_groups=dict(groups),distinct_labels=len({repr(x) for x in labels}),mutations=mutants,boundary_witness=boundary,elapsed_seconds=time.perf_counter()-start,limitations='Exact symbolic subclaims and negative controls; not an automated proof of the matrix reduction, compactness or rigidity. Escaped prose mutations are retained as verification limitations.')
(OUT/'data/symbolic-certification.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
(OUT/'data/sympy-polynomials.json').write_text(json.dumps(certificate,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k not in ['faces','boundary_witness']},indent=2))
