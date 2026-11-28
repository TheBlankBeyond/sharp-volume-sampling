"""Exact portion of Claude's supplied sun_family_frobenius.py.
Reproduces the specialization of Sun v1 eqs. (8),(11); no numerical search.
This verifies the family lower-bound construction, not the global upper bound.
"""
import sympy as sp
# exact: symmetric optimum z1=z2=s, z3=w; equalize payoffs
s, w = sp.symbols('s w', positive=True)
P12 = ((1-s**2) + (1-s**2))/w**2            # blocks 1,2 (p=1,1), k=3
P13 = 2*((1-s**2) + (1-w**2)/2)/s**2        # blocks 1,3 (p=1,2), k=2
sol = sp.solve([sp.Eq(P12, P13), sp.Eq(2*s**2 + w**2, 1)], [s, w], dict=True)
for so in sol:
    v = sp.nsimplify(sp.simplify(P12.subs(so)))
    print("exact equalized value:", sp.radsimp(v), "=", sp.N(v), " equals 3+sqrt5:", sp.simplify(v - (3+sp.sqrt(5))) == 0)

assert sol
assert any(sp.simplify(P12.subs(so)-(3+sp.sqrt(5)))==0 for so in sol)
print('PASS: exact Sun-family lower-bound calculation')
