"""Post-reconstruction crosscheck of the other AI review's compact ABC chart.

This script was written AFTER reading report05; it is not a blind reconstruction.
It imports no other checker or generated coefficient packet.
"""
from pathlib import Path
from datetime import datetime,timezone
import sys,json,hashlib
# Dependencies are supplied by requirements-core.txt, not a host cache.
import sympy as s
ROOT=Path(__file__).resolve().parents[1]
A,B,C,U=s.symbols('A B C U',nonnegative=True)
a=A*B*C;b=B*C;c=C;d=s.Integer(1)
h=(3-s.sqrt(5))/2;S=a+b+c+d;P=a*b+a*c+a*d+b*c+b*d+c*d
T=1+B+A*B+C*(B+A*B+A*B*B)
D=S-h*C*T
U0=h*T/D
v=A*B+1-U
E=a*c+a*d+b*d+c*d+(b-d)*C*U
G1=h*P*(a+b)-a*b*S
G2=h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h*h*P*P
G3=((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d
G4=2*h*P-(a+b)*(c+d)
F=h*P*(a+d)-a*d*S
rows=[]
def zero(name,expr):
    reduced=s.factor(s.cancel(expr))
    rows.append({'name':name,'pass':reduced==0,'residual':str(reduced)})
    if reduced!=0:raise AssertionError(name+': '+str(reduced))
zero('P_equals_C_T',P-C*T)
zero('F_over_C_at_C0',s.cancel(F/C).subs(C,0)-(h*(1+B+A*B)-A*B))
zero('F_over_C_min_C0',((h*(1+B+A*B)-A*B).subs(A,1).subs(B,1))-h*h)
zero('G1_scaled_formula',s.cancel(G1/(B*C*C))-(h*T*(A+1)-A*B*S))
zero('G1_at_C0_B1',s.cancel(G1/(B*C*C)).subs({C:0,B:1})-(h*A*A+h*h*A+2*h))
zero('G4_over_C_at_C0',s.cancel(G4/C).subs(C,0)-(2*h*(1+B+A*B)-B*(A+1)))
zero('G4_C0_min',(2*h*(1+B+A*B)-B*(A+1)).subs({A:1,B:1})-2*h*h)
zero('G3_over_C_at_C0',s.cancel(G3/C).subs(C,0)-h*h*(1+B+A*B))
zero('G3_over_C_at_B0',s.cancel(G3/C).subs(B,0)-h*h*(1-C))
f1=1+1/(C*U)
f2=1/(B*C)+1/(C*v)
fc=2*S/E
y=3*S/P
z1=3*S*U/(T*(1+C*U))
z2=3*S*B*v/(T*(B+v))
zc=3*(A*B*C+B+1+A*B+(B*C-1)*U)/(2*T)
zero('Z1_is_reciprocal_normalized_payoff',z1-y/f1)
zero('Z2_is_reciprocal_normalized_payoff',z2-y/f2)
zero('Zc_is_reciprocal_normalized_payoff',zc-y/fc)
zero('Z1_target_U0',z1.subs(U,U0)-3*h)
zero('Z2_U0_margin_scaled',(h*T*(B+v)-S*B*v).subs(U,U0)-S*s.cancel(G2/C**2)/D)
zero('Zc_U0_margin_scaled',(2*h*T-E/C).subs(U,U0)-s.cancel(G3/C)/D)
zero('Zc_endpoint_margin_scaled',(2*h*T-E/C).subs(U,1)-G4/C)

result={'status':'PASS','checks':rows,'check_count':len(rows),'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Post-read crosscheck of report05 compactification interfaces; no new theorem or external verification.'}
(ROOT/'data'/'academic_abc_crosscheck.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps(result,indent=2))
