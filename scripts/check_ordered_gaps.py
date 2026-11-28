"""Expand candidate inequalities in ordered gaps with h^2=3h-1."""

from __future__ import annotations

from fractions import Fraction as F
import math

N = 4


def cadd(x, y): return (x[0] + y[0], x[1] + y[1])
def cneg(x): return (-x[0], -x[1])
def cmul(x, y):
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c + 3*b*d)


class Poly:
    def __init__(self, terms=None): self.t = {e:c for e,c in (terms or {}).items() if c != (0,0)}
    @staticmethod
    def const(a=0,b=0): return Poly({(0,)*N:(F(a),F(b))})
    @staticmethod
    def var(i):
        e=[0]*N; e[i]=1
        return Poly({tuple(e):(F(1),F(0))})
    def __add__(self,o):
        if not isinstance(o,Poly): o=Poly.const(o)
        out=dict(self.t)
        for e,c in o.t.items(): out[e]=cadd(out.get(e,(F(0),F(0))),c)
        return Poly(out)
    __radd__=__add__
    def __neg__(self): return Poly({e:cneg(c) for e,c in self.t.items()})
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return o+(-self)
    def __mul__(self,o):
        if not isinstance(o,Poly): o=Poly.const(o)
        out={}
        for e,c in self.t.items():
            for f,d in o.t.items():
                g=tuple(e[i]+f[i] for i in range(N)); out[g]=cadd(out.get(g,(F(0),F(0))),cmul(c,d))
        return Poly(out)
    __rmul__=__mul__


def coeff_text(c):
    a,b=c
    if b==0:return str(a)
    return f"({a})+({b})h"


def exact_sign(c):
    """Sign of A+B(3-sqrt(5))/2 using rational arithmetic only."""
    a,b=c
    C=2*a+3*b
    if b == 0: return (C>0)-(C<0)
    if b > 0:
        if C < 0: return -1
        delta=C*C-5*b*b
        return (delta>0)-(delta<0)
    B=-b
    if C >= 0: return 1
    delta=C*C-5*B*B
    return -((delta>0)-(delta<0))


def main():
    x,p,q,r=[Poly.var(i) for i in range(4)]
    a=x; b=x+p; c=x+p+q; d=x+p+q+r
    S=a+b+c+d
    P=a*b+a*c+a*d+b*c+b*d+c*d
    h=Poly.const(0,1)
    polys={
      'q_lt_d': d*S-h*P,
      'u0_ge_a': h*P*(a+d)-a*d*S,
      'endpoint_f2': h*P*(a+b)-a*b*S,
      'f2_at_u0': h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h*h*P*P,
      'fc_at_u0': ((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d,
      'u0_gt_c_condition': h*P*(c+d)-c*d*S,
      'endpoint_fc': 2*h*P-(a+b)*(c+d),
    }
    hv=(3-math.sqrt(5))/2
    for name,Px in polys.items():
        negatives=[]
        for e,co in sorted(Px.t.items()):
            val=float(co[0])+float(co[1])*hv
            if exact_sign(co) < 0: negatives.append((e,coeff_text(co),val))
        print(name,'terms',len(Px.t),'negative_coeffs',len(negatives))
        if negatives:
            print(' ',negatives[:20])
        else:
            for e,co in sorted(Px.t.items()): print(' ',e,coeff_text(co))

    certified=('q_lt_d','endpoint_f2','f2_at_u0','fc_at_u0','endpoint_fc')
    for name in certified:
        assert all(exact_sign(co)>=0 for co in polys[name].t.values())
    bad=[(e,co) for e,co in polys['u0_ge_a'].t.items() if exact_sign(co)<0]
    assert len(bad)==1 and bad[0][0]==(2,0,0,1)
    # The only negative monomial belongs to the p=q=0 slice
    # x[4h^2 x^2 +(4h^2-1)xr+h^2 r^2]. Its discriminant is
    # 1-8h^2<0, while h^2>0; both signs are exact.
    h2=(F(-1),F(3))
    assert exact_sign(h2)>0 and exact_sign(cadd((F(1),F(0)),cmul((F(-8),F(0)),h2)))<0
    print('EXACT SIGN CERTIFICATE: PASS')


if __name__=='__main__': main()
