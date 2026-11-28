"""Exact certificate for the existing fixed-plane illustration, not x2(lambda).

No optimizer or inherited finite-spectrum optimum formula is used. This checks
the original inverse-block formulas and positivity of the displayed gap.
"""
from pathlib import Path
import json
import sympy as s
ROOT=Path(__file__).resolve().parents[1]
e=s.symbols('epsilon',positive=True);r=s.sqrt(5);z=(3-r)/4;eta=r-2;h=(3-r)/2
def block(trace,determinant):
    return e*(2*e+(1-e)*trace)/(e**2+e*(1-e)*trace+(1-e)**2*determinant)
best=e+e/(eta+(1-eta)*e)
cross=e*(1+e)/(e+z*(1-e)**2)
rare=1+e/(e+(3-r)*(1-e))
assert s.cancel(block(r-1,eta)-best,extension=r)==0
assert s.cancel(block(1,z)-cross,extension=r)==0
assert s.cancel(block(3-r,0)-rare,extension=r)==0
cross_gap=e**2*(14-6*r)*(1-e)*(e+(r-1)/2)/((3-r)**2*(e+(r-1)/4)*(e**2+e*(1+r)+1))
rare_gap=(5*r-11)*(1-e)*(e**2+e*(r-1)/2+1)/((r-2)*(3-r)*(e+(r-1)/4)*(e+1+r))
y=6*e*(1+e)/(1+4*e+e**2)
gap=e*(e**2+h*e+(r-1)/2)/(6*(e+1)*(e+(r-1)/4))
for actual,certificate in [(cross-best,cross_gap),(rare-best,rare_gap),(best/y-(3+r)/6,gap)]:
    assert s.cancel(actual-certificate,extension=r)==0
# Exact rational comparisons prove the signs of every irrational constant.
assert s.Rational(11,5)**2<5<s.Rational(7,3)**2
assert 2**2<5<3**2
# Thus all denominator factors and the gap numerator are positive for e>0;
# cross_gap and rare_gap additionally use 1-e>=0 on 0<e<=1.
result=dict(status='PASS',domain='0 < epsilon <= 1',arithmetic='Exact Q(sqrt5) rational identities and rational squared sign comparisons',
            identities=3,inverse_block_formulas=3,
            gap_formula=str(gap),fixed_plane_minimum='epsilon + epsilon/(eta+(1-eta)*epsilon)',
            scope='Exact fixed-plane illustration certificate; not a formula for optimized x2')
(ROOT/'data/fixed-plane-curve-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
