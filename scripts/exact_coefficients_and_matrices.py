"""Independent exact certificate reconstruction and original-objective controls."""
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal as D,getcontext
from itertools import product,combinations
import hashlib,json,platform,sys,time
OUT=Path(__file__).resolve().parents[1];DATA=OUT/'data';DATA.mkdir(exist_ok=True)
start=time.perf_counter();checks=0;getcontext().prec=100
def verify(v,label):
    global checks
    checks+=1
    if not v:raise AssertionError(label)
    if time.perf_counter()-start>60:raise RuntimeError('60-second independent-suite cap')
# Q(sqrt5), deliberately not the retained Q(h) implementation.
def qa(x,y):return(x[0]+y[0],x[1]+y[1])
def qn(x):return(-x[0],-x[1])
def qm(x,y):return(x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def qs(x):
    a,b=x
    if b==0:return(a>0)-(a<0)
    if a>=0 and b>=0:return 1
    if a<=0 and b<=0:return -1
    delta=a*a-5*b*b
    return ((delta>0)-(delta<0))*(1 if a>0 else -1)
class P:
    def __init__(self,data):self.d={e:q for e,q in data.items() if q!=(0,0)}
    @classmethod
    def scalar(cls,a,b=0):return cls({(0,0,0,0):(F(a),F(b))})
    @classmethod
    def variable(cls,i):e=[0]*4;e[i]=1;return cls({tuple(e):(F(1),F(0))})
    def __add__(self,v):
        if not isinstance(v,P):v=P.scalar(v)
        d=dict(self.d)
        for e,q in v.d.items():d[e]=qa(d.get(e,(F(0),F(0))),q)
        return P(d)
    __radd__=__add__
    def __neg__(self):return P({e:qn(q) for e,q in self.d.items()})
    def __sub__(self,v):return self+-v if isinstance(v,P) else self+(-v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        if not isinstance(v,P):v=P.scalar(v)
        d={}
        for e,q in self.d.items():
            for f,r in v.d.items():
                g=tuple(x+y for x,y in zip(e,f));d[g]=qa(d.get(g,(F(0),F(0))),qm(q,r))
        return P(d)
    __rmul__=__mul__
    def __pow__(self,n):
        r=P.scalar(1)
        for i in range(n):r=r*self
        return r
def exact_certificate():
    t,p,q,r=[P.variable(i) for i in range(4)];a=t;b=t+p;c=t+p+q;d=t+p+q+r
    h=P.scalar(F(3,2),F(-1,2));s=a+b+c+d;ep=a*b+a*c+a*d+b*c+b*d+c*d
    expr={
      'd_minus_theta':d*s-h*ep,
      'feasible_lower':h*ep*(a+d)-a*d*s,
      'endpoint_f2':h*ep*(a+b)-a*b*s,
      'interior_f2':h*ep*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*s-h*h*ep*ep,
      'interior_fc':((2*h-1)*ep+b*(a+c))*(d*s-h*ep)+(d-b)*h*ep*d,
      'endpoint_fc':2*h*ep-(a+b)*(c+d)}
    certified=['d_minus_theta','endpoint_f2','interior_f2','interior_fc','endpoint_fc']
    for name in certified:
        for e,value in expr[name].d.items():verify(qs(value)>=0,(name,e,value))
    for name,degree in [('interior_f2',4),('interior_fc',4),('endpoint_f2',3),('endpoint_fc',2)]:verify(qs(expr[name].d[(degree,0,0,0)])>0,(name,'strict t coefficient'))
    negatives=[e for e,value in expr['feasible_lower'].d.items() if qs(value)<0]
    verify(negatives==[(2,0,0,1)],('single exceptional monomial',negatives))
    hq=(F(3,2),F(-1,2));h2=qm(hq,hq)
    verify(qs(h2)>0,'quadratic leading sign');verify(qs(qa((F(1),F(0)),qm((F(-8),F(0)),h2)))<0,'quadratic discriminant')
    faces=[]
    for mask in range(1,16):
        active={i for i in range(4) if mask>>i&1};row={'active':['t','p','q','r'][0:0]}
        row['active']=[['t','p','q','r'][i] for i in sorted(active)]
        for name in ['interior_f2','interior_fc','endpoint_f2','endpoint_fc']:
            present=any({i for i,power in enumerate(e) if power}<=active for e in expr[name].d)
            row[name]='positive' if present else 'zero'
        faces.append(row)
    zeros=lambda name:[r['active'] for r in faces if r[name]=='zero']
    verify(zeros('interior_f2')==[['r']],'interior f2 zero locus')
    verify(zeros('interior_fc')==[['q'],['r']],'interior fc zero locus')
    verify(zeros('endpoint_f2')==[['q'],['r'],['q','r']],'endpoint f2 zero locus')
    verify(zeros('endpoint_fc')==[['r']],'endpoint fc zero locus')
    payload={'polynomials':{name:[dict(powers=e,A=str(v[0]),B=str(v[1]),sign=qs(v)) for e,v in sorted(poly.d.items())] for name,poly in expr.items()},'faces':faces,'interpretation':'Each scalar coefficient A+B*sqrt5 has its exact real sign checked. No requirement that A and B separately be nonnegative.'}
    (DATA/'independent-polynomial-certificate.json').write_text(json.dumps(payload,indent=2)+'\n',encoding='utf-8')
    return {name:len(poly.d) for name,poly in expr.items()}
PAIRS=list(combinations(range(4),2))
def spectral(v,values):return [[sum((values[k]*v[i][k]*v[j][k] for k in range(4)),D(0)) for j in range(4)] for i in range(4)]
def residual(k,pair):
    i,j=pair;den=k[i][i]*k[j][j]-k[i][j]*k[j][i]
    return sum((k[l][l]-(k[l][i]*k[i][l]*k[j][j]-k[l][i]*k[j][l]*k[i][j]-k[l][j]*k[i][l]*k[j][i]+k[l][j]*k[j][l]*k[i][i])/den for l in range(4)),D(0))
def inverse_complement(l,pair):
    i,j=[x for x in range(4) if x not in pair];return (l[i][i]+l[j][j])/(l[i][i]*l[j][j]-l[i][j]*l[j][i])
def protecting(mu):
    a,b,c,d=mu;s=sum(mu);ep=sum((x*y for x,y in combinations(mu,2)),D(0));h=(D(3)-D(5).sqrt())/2
    if c==a:
        return [[D(x)/2 for x in row] for row in [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]],'one-exceptional'
    theta=h*ep/s;u=min(c,theta*d/(d-theta));x=(u-a)/(2*(c-a))
    verify(D(0)<=x<=D('0.5'),('protecting parameter',mu,x))
    r=x.sqrt();v=(D('0.5')-x).sqrt();w=D('0.5').sqrt()
    return [[v,D(0),r,w],[-r,w,v,D(0)],[v,D(0),r,-w],[r,w,-v,D(0)]],'interior' if u<c else 'endpoint'
def matrix_controls():
    cases=set()
    for base in [1,2]:
        for p,q,r in product(range(3),repeat=3):cases.add((base,base+p,base+p+q,base+p+q+r))
    for n in range(1,9):
        z=10**n
        for mu in [(1,1,z,z),(1,z,z*z,z*z),(1,1,1,z),(1,1,z,2*z),(1,z,z*z,z*z*z)]:cases.add(mu)
    records=[]
    for ints in sorted(cases):
        mu=list(map(D,ints));v,branch=protecting(mu);lam=[1/x for x in mu];k=spectral(v,lam);l=spectral(v,mu)
        errors=[residual(k,I) for I in PAIRS];dual=[inverse_complement(l,I) for I in PAIRS]
        e2=sum((x*y for x,y in combinations(lam,2)),D(0));e3=sum((x*y*z for x,y,z in combinations(lam,3)),D(0));y=3*e3/e2
        target=(3+D(5).sqrt())/6*y;avg=sum(((k[i][i]*k[j][j]-k[i][j]*k[j][i])*err for (i,j),err in zip(PAIRS,errors)),D(0))/e2
        verify(abs(avg-y)<D('1e-65'),('volume mean',ints))
        verify(max(abs(x-z) for x,z in zip(errors,dual))<D('1e-65'),('primal versus complement',ints))
        verify(min(errors)>=target-D('1e-65'),('protecting bound',ints))
        if branch!='one-exceptional':
            a,b,c,d=mu;x=v[0][2]*v[0][2];s=sum(mu)
            f1=1/d+1/(a+2*x*(c-a));f2=1/b+1/(c-2*x*(c-a))
            fc=s/(2*((a+d)*(b+c)/4+x*(c-a)*(b-d)/2))
            verify(abs(errors[PAIRS.index((1,3))]-f1)<D('1e-65'),('selected24=complement13',ints))
            verify(abs(errors[PAIRS.index((0,2))]-f2)<D('1e-65'),('selected13=complement24',ints))
            verify(all(abs(errors[i]-fc)<D('1e-65') for i,pair in enumerate(PAIRS) if pair not in [(0,2),(1,3)]),('four cross levels',ints))
        records.append(dict(inverse_spectrum=ints,branch=branch,ratio=str(min(errors)/y),margin=str(min(errors)-target),primal_complement_difference=str(max(abs(x-z) for x,z in zip(errors,dual)))))
    # Intentional falsifier for the false every-orientation reading.
    eps=F(1,100);diagonal_ratio=(1+4*eps+eps*eps)/(3*(1+eps));verify(qs((diagonal_ratio-F(1,2),F(-1,6)))<0,'diagonal orientation violates false universal reading')
    # Fixed limiting tail plane, evaluated from the original K objective.
    z=(D(3)-D(5).sqrt())/4;eta=D(5).sqrt()-2
    u1=[(2*z).sqrt(),(eta/2).sqrt(),(2*z).sqrt(),-(eta/2).sqrt()];u2=[D(0),D('0.5').sqrt(),D(0),D('0.5').sqrt()]
    v1=[D('0.5').sqrt(),D(0),-D('0.5').sqrt(),D(0)];v2=[(eta/2).sqrt(),-(2*z).sqrt(),(eta/2).sqrt(),(2*z).sqrt()]
    v=[[v1[i],v2[i],u1[i],u2[i]] for i in range(4)];sequence=[]
    for n in range(1,9):
        t=D(10)**(-n);lam=[D(1),t,t*t,t*t];k=spectral(v,lam);e2=sum((x*y for x,y in combinations(lam,2)),D(0));e3=sum((x*y*z for x,y,z in combinations(lam,3)),D(0));y=3*e3/e2
        sequence.append(dict(t=str(t),ratio=str(min(residual(k,I) for I in PAIRS)/y),trace_normalized_second=str(t/sum(lam))))
    verify(abs(D(sequence[-1]['ratio'])-(3+D(5).sqrt())/6)<D('1e-7'),'multiscale counterexample convergence diagnostic')
    (DATA/'independent-matrix-controls.json').write_text(json.dumps(dict(cases=records,multiscale=sequence,negative_control=dict(diagonal_ratio=str(diagonal_ratio),meaning='False all-matrix quantifier refuted; does not refute the actual minimax theorem.')),indent=2)+'\n',encoding='utf-8')
    return len(cases)
if __name__=='__main__':
    try:
        terms=exact_certificate();cases=matrix_controls();result=dict(status='PASS',checks=checks,polynomial_term_counts=terms,matrix_cases=cases,decimal_precision=getcontext().prec,elapsed_seconds=time.perf_counter()-start,python=sys.version.split()[0],code_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),limitations='Exact polynomial identities plus finite matrix controls; complete theorem relies on analytic weighted lemma, compactness and branch arguments. Same AI project, no external or formal-kernel proof certification.')
    except Exception as e:
        result=dict(status='FAIL-OR-PARTIAL',checks=checks,error=repr(e),elapsed_seconds=time.perf_counter()-start)
        (DATA/'independent-audit-summary.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');raise
    (DATA/'independent-audit-summary.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,indent=2))
