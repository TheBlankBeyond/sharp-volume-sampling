"""Independent Fraction-arithmetic rational-projector hostile controls."""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from decimal import Decimal as D,getcontext
import json,hashlib,sys,time
ROOT=Path(__file__).resolve().parents[1];START=time.monotonic()
PAIRS=list(combinations(range(4),2));getcontext().prec=80
target_r=(((D(5).sqrt()-1)/4).sqrt())

def over_gamma(b):
    return b>3 and (b-3)**2>5

def assess(x,label):
    aa=sum(r[0]**2 for r in x);bb=sum(r[0]*r[1] for r in x);cc=sum(r[1]**2 for r in x)
    dd=aa*cc-bb*bb
    assert dd>0
    def q(i,j):
        v,w=x[i],x[j]
        return (cc*v[0]*w[0]-bb*(v[0]*w[1]+v[1]*w[0])+aa*v[1]*w[1])/dd
    Q=[[q(i,j) for j in range(4)] for i in range(4)]
    assert all(sum(Q[i][k]*Q[k][j] for k in range(4))==Q[i][j] for i in range(4) for j in range(4))
    assert sum(Q[i][i] for i in range(4))==2
    minors=[Q[i][i]*Q[j][j]-Q[i][j]**2 for i,j in PAIRS]
    assert sum(minors)==1 and min(minors)>=0
    payoffs=[(Q[i][i]+Q[j][j])/d for (i,j),d in zip(PAIRS,minors) if d>0]
    b=min(payoffs)
    return dict(label=label,B=str(b),decimal=float(b),over_gamma=over_gamma(b),
        zero_minors=sum(d==0 for d in minors),matrix_X=[[str(v) for v in r] for r in x])

rows=[]
for a,b,c,d in product([-2,-1,0,1,2],repeat=4):
    rows.append(assess([[F(1),F(0)],[F(0),F(1)],[F(a),F(b)],[F(c),F(d)]],f'chart-{a}-{b}-{c}-{d}'))
for digits in [2,3,4,6,8,10,12,16,20,30]:
    den=10**digits;middle=int(target_r*den)
    for offset in [-2,-1,0,1,2]:
        r=F(middle+offset,den)
        for eps in [F(0),F(1,den),F(-1,den),F(1,100)]:
            rows.append(assess([[F(1),F(0)],[r,F(1)],[F(1),eps],[-r,F(1)]],f'equality-near-{digits}-{offset}-{eps}'))
best=max(rows,key=lambda r:r['decimal'])
out=dict(python=sys.version.split()[0],script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    elapsed_seconds=time.monotonic()-START,checks=len(rows),candidate_count=sum(r['over_gamma'] for r in rows),
    best=best,cases=rows,interpretation='Finite exact falsification controls, not universal proof')
(ROOT/'data/counterexample-exact-projectors.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print(json.dumps({k:out[k] for k in ['checks','candidate_count','elapsed_seconds','best']}))
