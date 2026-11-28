"""Fresh symbolic audit of matrix/payoff/certificate interfaces.

Uses a separate implementation of the matrix and polynomial identities.
Success: exact identities, expected sign domains and face zero sets all hold.
Failure: any nonzero identity, unmatched coefficient/sign or missing face.
No numerical sampling is used and no global theorem is inferred from counts.
"""
from pathlib import Path
import sys, hashlib, json, platform, time
import re
from datetime import datetime, timezone
# Dependencies are supplied by requirements-core.txt, not a host cache.
import sympy as s

ROOT=Path(__file__).resolve().parents[1]
checks=[]
def check(name,condition,detail=None):
    checks.append({'name':name,'pass':bool(condition),'detail':detail})
    if not condition: raise AssertionError(name+': '+str(detail))
def zero(name,expression):
    reduced=s.factor(s.cancel(expression))
    check(name,reduced==0,str(reduced))
def sign5(expr):
    expr=s.expand(expr)
    beta=expr.coeff(s.sqrt(5))
    alpha=s.simplify(expr-beta*s.sqrt(5))
    assert alpha.is_Rational and beta.is_Rational,(expr,alpha,beta)
    if not beta:return int(bool(alpha>0))-int(bool(alpha<0))
    if not alpha:return int(bool(beta>0))-int(bool(beta<0))
    if alpha>0 and beta>0:return 1
    if alpha<0 and beta<0:return -1
    delta=alpha**2-5*beta**2
    if delta==0:raise AssertionError('unexpected irrational cancellation')
    return (1 if delta>0 else -1)*(1 if alpha>0 else -1)

start=time.perf_counter()
a,b,c,d,x,u=s.symbols('a b c d x u',positive=True)
h=(3-s.sqrt(5))/2
S=a+b+c+d
P=a*b+a*c+a*d+b*c+b*d+c*d
theta=h*P/S
half=s.Rational(1,2)
W=s.Matrix([[s.sqrt(half-x),0,s.sqrt(x),s.sqrt(half)],[-s.sqrt(x),s.sqrt(half),s.sqrt(half-x),0],[s.sqrt(half-x),0,s.sqrt(x),-s.sqrt(half)],[s.sqrt(x),s.sqrt(half),-s.sqrt(half-x),0]])
check('orthogonality',all(s.simplify(v)==0 for v in W.T*W-s.eye(4)))
L=s.simplify(W*s.diag(a,b,c,d)*W.T)
payoffs={}
for i in range(4):
    for j in range(i+1,4):
        B=L.extract([i,j],[i,j])
        value=s.cancel(s.trace(B)/B.det())
        payoffs[str(i+1)+str(j+1)]=value
f1=1/d+1/(a+2*x*(c-a))
f2=1/b+1/(c-2*x*(c-a))
H=(a+d)*(b+c)/4+x*(c-a)*(b-d)/2
fc=S/(2*H)
for pair,value in payoffs.items():zero('full_matrix_payoff_'+pair,value-({'13':f1,'24':f2}.get(pair,fc)))
zero('inverse_spectrum_mean',3*S/P-3*sum(1/(r*t*v) for r,t,v in [(a,b,c),(a,b,d),(a,c,d),(b,c,d)])/(sum(1/(r*t) for r,t in [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)])))
zero('target_reciprocal',(3+s.sqrt(5))/6*3*S/P-1/theta)
zero('h_minimal_polynomial',h*h-3*h+1)

G0=d*S-h*P
F=h*P*(a+d)-a*d*S
G1=h*P*(a+b)-a*b*S
G2=h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h*h*P*P
G3=((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d
G4=2*h*P-(a+b)*(c+d)
f1u=1/d+1/u
f2u=1/b+1/(a+c-u)
Hu=((a+d)*(b+c)+(u-a)*(b-d))/4
fcu=S/(2*Hu)
u0=theta*d/(d-theta)
zero('admissibility_d_minus_theta',(d-theta)-G0/S)
zero('admissibility_u0_minus_a',(u0-a)-F/(S*(d-theta)))
zero('interior_balancing',f1u.subs(u,u0)-1/theta)
zero('interior_f2_positive_factor',(f2u.subs(u,u0)-1/theta)*S*(d-theta)*b*(a+c-u0)*theta-G2)
zero('interior_fc_positive_factor',(fcu.subs(u,u0)-1/theta)*4*Hu.subs(u,u0)*theta*S*(d-theta)-G3)
zero('endpoint_f2_positive_factor',(f2u.subs(u,c)-1/theta)*S*theta*a*b-G1)
zero('endpoint_fc_positive_factor',(fcu.subs(u,c)-1/theta)*theta*(a+b)*(c+d)-G4)
zero('endpoint_f1_branch',(f1u.subs(u,c)-1/theta)*c*d*theta-(theta*(c+d)-c*d))

t,p,q,r=s.symbols('t p q r',nonnegative=True)
gaps={a:t,b:t+p,c:t+p+q,d:t+p+q+r}
variables=[t,p,q,r]
coefficient_rows={}
poly_map={'G0':G0,'F':F,'G1':G1,'G2':G2,'G3':G3,'G4':G4}
expected={'G0':10,'G1':14,'G2':31,'G3':33,'G4':9}
for name,expr in poly_map.items():
    poly=s.Poly(s.expand(expr.subs(gaps,simultaneous=True)),*variables)
    rows=[]
    for powers,coefficient in poly.terms():
        sign=sign5(coefficient)
        rows.append({'powers':powers,'coefficient':str(coefficient),'sign':sign})
    coefficient_rows[name]=rows
    if name!='F':
        check(name+'_term_count',len(rows)==expected[name],len(rows))
        check(name+'_all_positive_coefficients',all(v['sign']>0 for v in rows))
        pure=next(v for v in rows if v['powers'][0]==poly.total_degree() and not any(v['powers'][1:]))
        check(name+'_positive_pure_t',pure['sign']>0)
    else:
        negatives=[v for v in rows if v['sign']<0]
        check('F_only_negative_t2r',len(negatives)==1 and negatives[0]['powers']==(2,0,0,1),negatives)
    if name=='F':zero('F_negative_slice',expr.subs(gaps,simultaneous=True).subs({p:0,q:0})-t*(4*h*h*t*t+(4*h*h-1)*t*r+h*h*r*r))
check('feasibility_discriminant_negative',sign5(1-8*h*h)<0)

faces=[]
for mask in range(1,16):
    active={i for i in range(4) if mask&(1<<i)}
    zeros={name:not any(all(power==0 or i in active for i,power in enumerate(row['powers'])) for row in rows) for name,rows in coefficient_rows.items() if name!='F'}
    expected_zeros={'G2':active<={3},'G3':active<={2} or active<={3},'G1':active<={2,3},'G4':active<={3}}
    for name,value in expected_zeros.items():check('face_'+str(mask)+'_'+name,zeros[name]==value,{'active':[str(variables[i]) for i in active],'zero':zeros[name]})
    faces.append({'mask':mask,'active':[str(variables[i]) for i in active],'zeros':zeros})

# Independently check the previously implicit rank-one exclusion algebra.
small=a+b+c
balanced_x=(small/3-a)/(2*(c-a))
zero('rank_one_f1',f1.subs(x,balanced_x)-(1/d+3/small))
zero('rank_one_fc_ratio',fc.subs(x,balanced_x)/(3*S/P)-2*(d*small+a*b+a*c+b*c)/(2*d*small+3*a*c+small*b))
zero('rank_one_fc_difference',2*(d*small+a*b+a*c+b*c)-(2*d*small+3*a*c+small*b)-(c-b)*(b-a))
zero('rank_one_f1_ratio',f1.subs(x,balanced_x)/(3*S/P)-(3+small/d)*(1+(a*b+a*c+b*c)/(d*small))/(3*(1+small/d)))
E=h*P*(c+d)-c*d*S
zero('endpoint_branch_identity',(u0-c)*(d-theta)-E/S)
zero('endpoint_zero_face_infeasible',E.subs({a:0,b:0})-(h-1)*c*d*(c+d))

# The triple-eigenvalue branch is handled by its own explicit rank-one update.
B=s.Matrix([[a+(d-a)/4,(d-a)/4],[(d-a)/4,a+(d-a)/4]])
zero('one_exceptional_payoff',s.trace(B)/B.det()-(3*a+d)/(a*(a+d)))
zero('one_exceptional_equals_mean',(3*S/P).subs({b:a,c:a})-(3*a+d)/(a*(a+d)))

# Exact implicit derivative calculation for the independent weighted lemma.
Uweight,Wweight,Aprod,m=s.symbols('Uweight Wweight Aprod m',positive=True)
D=1+2*(Uweight-Wweight)*m
mp=2*Uweight*Aprod/D
mpp=s.diff(mp,Aprod)+s.diff(mp,m)*mp
derivative_difference=s.factor(mpp-2*Uweight/D**3)
zero('weighted_m_second_derivative',s.factor(derivative_difference).subs(Aprod**2,(m+(Uweight-Wweight)*m*m)/Uweight))
zero('weighted_phi_zero',(1/Uweight+(2*Uweight-Wweight)/Uweight*0)-1/Uweight)
zero('weighted_phi_endpoint',(1/Uweight+(2*Uweight-Wweight)/Uweight/Wweight)-2/Wweight)
gamma=3+s.sqrt(5)
zero('weighted_gamma_constant',((gamma-1)*gamma)/(4*(gamma-1)+gamma)-1)

# Recover the displayed extremal projector from its rows; all blocks are checked.
z=(3-s.sqrt(5))/4
eta=s.sqrt(5)-2
U=s.Matrix([[s.sqrt(2*z),0],[s.sqrt(eta/2),s.sqrt(half)],[s.sqrt(2*z),0],[-s.sqrt(eta/2),s.sqrt(half)]])
check('extremal_frame_parseval',all(s.simplify(v)==0 for v in U.T*U-s.eye(2)))
Q=s.simplify(U*U.T)
expected_q={'12':z,'13':0,'14':z,'23':z,'24':eta,'34':z}
for pair,target in expected_q.items():
    i,j=int(pair[0])-1,int(pair[1])-1
    block=Q.extract([i,j],[i,j])
    zero('extremal_minor_'+pair,block.det()-target)
    if pair!='13':zero('extremal_payoff_'+pair,s.trace(block)/block.det()-gamma)
check('singular_remaining_block',Q.extract([0,2],[0,2]).det()==0)

# Audit the ACTUAL appendix typesetting rather than trusting a generated packet.
manuscript_path=ROOT/'manuscript/main.tex'
manuscript=manuscript_path.read_text(encoding='utf-8')
appendix=manuscript[manuscript.index(r'\section{Exact coefficient certificate}'):]
sections=re.split(r'\\subsection\*',appendix)[1:]
check('appendix_six_polynomial_tables',len(sections)==6)
table_counts={}
for name,section in zip(['G0','F','G1','G2','G3','G4'],sections):
    rows=re.findall(r'^\$(.*?)\$ & \$(.*?)\$ & \$([+-])\$\\\\',section,re.M)
    actual=0
    for monomial,coef,sign in rows:
        powers={str(v):0 for v in variables}
        for var,exp in re.findall(r'([tpqr])(?:\^\{?(\d+)\}?)?',monomial):powers[var]+=int(exp or 1)
        coefficient=re.sub(r'\\frac\{(-?\d+)\}\{(\d+)\}',r'(\1/\2)',coef).replace(r'\sqrt5','sqrt(5)')
        coefficient=re.sub(r'(\d|\))(?=sqrt)',r'\1*',coefficient)
        coefficient=s.sympify(coefficient)
        check('appendix_sign_'+name+'_'+monomial,sign5(coefficient)==(1 if sign=='+' else -1))
        actual+=coefficient*s.prod(v**powers[str(v)] for v in variables)
    table_counts[name]=len(rows)
    check('appendix_table_row_count_'+name,len(rows)==len(coefficient_rows[name]))
    zero('appendix_table_exact_'+name,actual-poly_map[name].subs(gaps,simultaneous=True))

result={'status':'PASS','checks':checks,'check_count':len(checks),'matrix_payoffs':{k:str(v) for k,v in payoffs.items()},'coefficient_rows':coefficient_rows,'faces':faces,'actual_tex_table_counts':table_counts,'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'manuscript_sha256':hashlib.sha256(manuscript_path.read_bytes()).hexdigest(),'python':sys.version.split()[0],'sympy':s.__version__,'elapsed_seconds':time.perf_counter()-start,'limitations':'Exact identity/sign/interface audit. Does not by itself prove all analytic compactness, weighted lemma, equality or novelty claims; no proof kernel or external human review.'}
(ROOT/'data'/'academic_matrix_polynomial_audit.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k not in ['checks','coefficient_rows','faces','matrix_payoffs']},indent=2))
