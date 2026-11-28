"""Exact finite certification of the accepted ancillary orbit facts.

All arithmetic is in Q(sqrt(5),sqrt(5*sqrt(5)-11)); no floating comparison,
numerical search, abstract-projector formalization or new global theorem.
"""
from pathlib import Path
from itertools import permutations,product,combinations
import json
import sympy as s

ROOT=Path(__file__).resolve().parents[1]
field=s.QQ.algebraic_field(s.sqrt(5),s.sqrt(5*s.sqrt(5)-11))
cv=field.from_sympy;zero=field.zero;one=field.one
z=cv((3-s.sqrt(5))/4);eta=cv(s.sqrt(5)-2);beta=cv(s.sqrt(5*s.sqrt(5)-11)/2)
q=[[2*z,beta,2*z,-beta],[beta,(eta+one)/2,beta,(one-eta)/2],
   [2*z,beta,2*z,-beta],[-beta,(one-eta)/2,-beta,(eta+one)/2]]
for i in range(4):
    for j in range(4):assert sum((q[i][k]*q[k][j] for k in range(4)),zero)==q[i][j]
assert sum((q[i][i] for i in range(4)),zero)==2*one
target=[z,zero,z,z,eta,z];payoffs=[]
for (i,j),expect in zip(combinations(range(4),2),target):
    determinant=q[i][i]*q[j][j]-q[i][j]**2
    assert determinant==expect
    if determinant!=zero:
        value=(q[i][i]+q[j][j])/determinant
        assert value==cv(3+s.sqrt(5));payoffs.append(value)
assert len(payoffs)==5
orbit={};
for perm in permutations(range(4)):
    for signs in product([-1,1],repeat=4):
        image=tuple(signs[i]*signs[j]*q[perm[i]][perm[j]] for i in range(4) for j in range(4))
        orbit.setdefault(image,(perm,signs))
assert len(orbit)==48
complement=tuple((one if i==j else zero)-q[i][j] for i in range(4) for j in range(4))
assert complement in orbit
perm=(1,0,3,2);signs=(1,-1,-1,1)
assert tuple(signs[i]*signs[j]*q[perm[i]][perm[j]] for i in range(4) for j in range(4))==complement
result=dict(status='PASS',arithmetic='Exact algebraic number field; no tolerance',orbit_cardinality=48,
            finite_payoffs=5,singular_pair_1_based=[1,3],complement_witness_permutation_0_based=perm,
            complement_witness_signs=signs,scope='Ancillary exact finite certificate, not a Lean proof or global maximization certificate')
(ROOT/'data/ancillary-orbit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
