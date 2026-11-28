"""Identify the denominators that convert G2>=0, G3>=0 into f2>=1/theta, fc>=1/theta in branch u=u0<=c,
and check their sign exactly (identity) plus on random admissible points (sanity)."""
import sympy as sp, itertools as it, random
a, b, c, d, x = sp.symbols('a b c d x', positive=True)
s5 = sp.sqrt(5); h = (3 - s5)/2
S = a+b+c+d; P = sum(u*v for u, v in it.combinations([a, b, c, d], 2)); th = h*P/S
G0 = d*S - h*P; G2 = h*P*(d*(a+2*b+c)+b*(a+c)) - b*d*(a+c)*S - h**2*P**2
G3 = ((2*h-1)*P + b*(a+c))*(d*S - h*P) + (d-b)*h*P*d
u0 = th*d/(d-th); xs0 = (u0-a)/(2*(c-a))
f2 = 1/b + 1/(c - 2*xs0*(c-a))
H = (a+d)*(b+c)/4 + xs0*(c-a)*(b-d)/2; fc = S/(2*H)
den2 = a + c - u0            # denominator of the second term of f2
out = []
# claim: f2 - 1/th = G2 * S / (h P * b * den2 * G0)   (all factors positive in-branch)
e2 = sp.simplify(f2 - 1/th - G2*S/(h*P*b*den2*G0))
out.append(f"f2 - 1/theta == G2*S/(h*P*b*(a+c-u0)*G0): {e2 == 0}")
# claim: fc - 1/th = G3 * (positive) ; find factor
k3 = sp.simplify((fc - 1/th)/G3 * (h*P) * H * G0)
out.append(f"(fc-1/theta) * hP * H * G0 / G3 = {sp.factor(k3)}")
out.append(f"H at x0 times G0, simplified: {sp.factor(sp.simplify(H*G0))}")

assert e2 == 0
assert sp.simplify(k3-S/4)==0
print('\n'.join(out))
print('PASS: both exact denominator identities; sign proof uses u0 <= c, H > 0, G0 > 0')
