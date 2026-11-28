"""Separately coded same-project figure audit via complementary inverse blocks.

The figure generator uses Decimal and primal residuals. This checker uses
mpmath120digits and the inverse-complement identity; no generator import.
"""
from pathlib import Path
import sys,json,csv,hashlib,itertools
from datetime import datetime,timezone
# Dependencies are supplied by requirements-core.txt, not a host cache.
import mpmath as mp
mp.mp.dps=120
ROOT=Path(__file__).resolve().parents[1]
P=ROOT/'figures'
payload=json.loads((P/'verified_data.json').read_text())
r=mp.sqrt(5);z=(3-r)/4;eta=r-2
U=mp.matrix([[mp.sqrt(2*z),0],[mp.sqrt(eta/2),1/mp.sqrt(2)],[mp.sqrt(2*z),0],[-mp.sqrt(eta/2),1/mp.sqrt(2)]])
Q=U*U.T
pairs=list(itertools.combinations(range(4),2))
checks=[]
max_error=mp.mpf(0)
def close(name,a,b,tol=mp.mpf('1e-85')):
    global max_error
    error=abs(a-b);max_error=max(max_error,error)
    checks.append({'name':name,'pass':error<tol,'absolute_error':mp.nstr(error,12)})
    assert error<tol,(name,mp.nstr(error,20))
for i in range(2):
    for j in range(2):close('Parseval_'+str(i)+str(j),(U.T*U)[i,j],int(i==j),mp.mpf('1e-110'))
for i in range(4):
    for j in range(4):close('projector_'+str(i)+str(j),(Q*Q)[i,j],Q[i,j],mp.mpf('1e-110'))

def independent(eps):
    K=mp.eye(4)-(1-eps)*Q
    L=mp.eye(4)+(1/eps-1)*Q
    dets=[];errors=[]
    for i,j in pairs:
        dets.append(K[i,i]*K[j,j]-K[i,j]**2)
        k,l=[v for v in range(4) if v not in (i,j)]
        errors.append((L[k,k]+L[l,l])/(L[k,k]*L[l,l]-L[k,l]**2))
    normal=sum(dets)
    probabilities=[v/normal for v in dets]
    mean=sum(p*e for p,e in zip(probabilities,errors))
    return K,L,dets,probabilities,errors,mean,min(errors)/mean

eps=mp.mpf(payload['epsilon'])
K,L,dets,probabilities,errors,mean,ratio=independent(eps)
A=mp.eye(4)-(1-mp.sqrt(eps))*Q
for i in range(4):
    for j in range(4):close('published_column_'+str(i)+str(j),A[i,j],mp.mpf(payload['A'][i][j]))
for n,row in enumerate(payload['six_pairs']):
    pair=str(pairs[n][0]+1)+str(pairs[n][1]+1)
    assert pair==row['pair']
    for name,a,b in [('determinant',dets[n],row['determinant']),('probability',probabilities[n],row['probability']),('residual',errors[n],row['residual']),('weighted',probabilities[n]*errors[n],row['weighted_contribution'])]:close(pair+'_'+name,a,mp.mpf(b))
close('published_mean',mean,mp.mpf(payload['volume_mean']))
close('published_best_over_mean',ratio,mp.mpf(payload['best_pair_ratio']))
for i in range(4):
    for j in range(4):close('published_Gram_'+str(i)+str(j),K[i,j],mp.mpf(payload['K'][i][j]))
curve=list(csv.DictReader((P/'curve.csv').open()))
for n,row in enumerate(curve):
    eps=mp.mpf(row['epsilon']);_,_,_,_,_,mean,ratio=independent(eps)
    close('curve_'+str(n)+'_fixed',ratio,mp.mpf(row['fixed_plane_best_over_mean']))
    close('curve_'+str(n)+'_diagonal',2*eps/mean,mp.mpf(row['diagonal_best_over_mean']))
    close('curve_'+str(n)+'_xaxis',-mp.log10(eps),mp.mpf(row['minus_log10_epsilon']))
    close('curve_'+str(n)+'_constant',(3+r)/6,mp.mpf(row['cstar']))


gaps=list(csv.DictReader((P/'strict_gap.csv').open()))
assert len(gaps)==len(curve)
for n,row in enumerate(gaps):
    exact=mp.mpf(curve[n]['fixed_plane_best_over_mean'])-mp.mpf(curve[n]['cstar'])
    assert exact>0
    close('log_gap_'+str(n),exact,mp.mpf(row['fixed_plane_ratio_minus_cstar']))

hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in P.iterdir() if p.is_file() and p.suffix in ['.png','.pdf','.svg','.csv','.json']}
result={'status':'PASS','check_count':len(checks),'precision':120,'checks':checks,'curve_rows':len(curve),'six_pair_rows':len(payload['six_pairs']),'largest_absolute_error':mp.nstr(max_error,16),'figure_hashes':hashes,'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'method':'Separately coded same-project mpmath inverse-complement audit of Decimal primal data. Final PNG/PDF/SVG rendering inspected separately; not human peer review.','limitations':'Finite numerical and figure semantic audit, not a proof of the sharp optimized theorem.'}
(ROOT/'data'/'academic_visual_audit.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
