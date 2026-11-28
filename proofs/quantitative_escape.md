# Quantitative escape from the sharp spectral regime

This note explains the quantitative bounds formalized in `SpectralNecessity.lean` and `UniformCertificates.lean`, supplementing the manuscript's conventional compactness proof.

Use $h=(3-\sqrt5)/2$ and $k=10^{-4}$. For an ordered positive spectrum put $A=\lambda_2/\lambda_1$, $B=\lambda_3/\lambda_2$, $C=\lambda_4/\lambda_3$. Thus $0<A,B,C\le1$; the scaled inverse spectrum is $(ABC,BC,C,1)$.

Define the following polynomials (the subscripts distinguish them from the original unscaled $S,P$):

$$
S_c=1+C(1+B+AB),\quad T_c=1+B+AB+C(B+AB+AB^2),\quad D_c=S_c-hCT_c,
$$
$$
G=[(2h-1)T_c+BC(AB+1)]D_c+(1-BC)hT_c.
$$

The closed-cube bounds proved by the exact coefficient identities are

$$
1\le S_c\le4,\quad1\le T_c\le6,\quad T_c\le5B+1,\quad1\le D_c\le4,
$$
$$
G\ge h^2(1-C)^3,\qquad G\ge B^4C^3/16.
$$

The last two inequalities follow by subtracting the displayed monomials from the ordered-gap expansion and checking the remaining nonnegative coefficients: `g3_r_cubic_bound`, `g3_sum_fourth_bound`, then `compact_chart_c_gap_bound` and `compact_chart_b_gap_bound`.

Set

$$
F_c=hT_c(ABC+1)-AB S_c,\quad H_1=hT_c(A+1)-AB S_c,
$$
$$
H_2=hT_c[AB+2B+1+BC(AB+1)]-B(AB+1)S_c-h^2T_c^2,
$$
$$
H_4=2hT_c-B(A+1)(C+1).
$$

The explicit `UniformCertificates.lean` identities give $F_c,H_1,H_2,H_4\ge k$. For example, substitute the nonnegative gaps $(ABC,(1-A)BC,(1-B)C,1-C)$, whose sum is one, into the four ordered-gap lower certificates and cancel the positive factors $C$, $BC^2$, or $C^2$. These are exactly the factors printed in `compact_chart_extended_identities`. This is polynomial positivity, rather than a numerical estimate.

Write

$$
U_0=hT_c/D_c,\quad W=\min(1,U_0),\quad
\delta=\min(k/200,G/100),\quad U=\min(1,U_0-\delta).
$$

For a parameter $X$ define $V_X=AB+1-X$, $E_X=ABC+B+1+AB+(BC-1)X$ and

$$
M_2(X)=hT_c(B+V_X)-S_c B V_X,\qquad M_3(X)=2hT_c-E_X.
$$

The exact interfaces are

$$
D_c(U_0-AB)=F_c,\quad D_cM_2(U_0)=S_cH_2,\quad
D_cM_3(U_0)=G,\quad M_2(1)=BH_1,\quad M_3(1)=H_4.
$$

They give $U_0-AB\ge k/4$ and therefore $AB\le U\le1$. Also $W-\delta\le U\le W$. At $W$, the two branches give

$$
M_2(W)\ge k/4,\qquad M_3(W)\ge25\delta.
$$

For the endpoint branch $U_0\ge1$, use $D_c\le hT_c$, $D_c\ge1$, $h<2/5$ and $T_c\le5B+1$ to infer $B\ge1/4$, hence $BH_1\ge k/4$. Here $H_4\ge k\ge200\delta$. For the interior branch use $D_c\le4$, $S_c\ge1$, $H_2\ge k$ and $G\ge100\delta$ in the two interfaces.

The perturbation is controlled by the exact identities

$$
M_2(U)=M_2(W)+(hT_c-S_cB)(W-U),
$$
$$
M_3(U)=M_3(W)-(1-BC)(W-U).
$$

Since $S_cB\le4$ and $0\le W-U\le\delta\le k/200$, these yield

$$
hT_c-D_cU\ge\delta,\quad M_2(U)\ge k/8,\quad M_3(U)\ge24\delta.
$$

This is `quantitative_chart_cleared_margins`. To see directly how it controls the original residuals, their three reciprocal objectives $y_2/f_i$ are

$$
Z_1=\frac{3S_cU}{T_c(1+CU)},\quad
Z_2=\frac{3S_cBV_U}{T_c(B+V_U)},\quad Z_c=\frac{3E_U}{2T_c}.
$$

All denominators are positive for positive $A,B,C$. They are bounded above respectively by $12$, $18$, and $12$. Subtracting each numerator from $3h$ times its denominator gives respectively $3(hT_c-D_cU)$, $3M_2(U)$ and $3M_3(U)$. Consequently every $Z_i\le3h-\delta/100$ (`quantitative_chart_reciprocal_bounds`).

For $\mu\ge0$, $(c_\star+\mu/4)(3h-\mu)\le1$, since $3hc_\star=1$ and $3h/4\le c_\star$. Taking $\mu=\delta/100$ and using positivity gives $f_i/y_2\ge c_\star+\delta/400$. The explicit protecting orientation realizes these three payoffs in the original matrix problem. Maximizing over orientations therefore proves

$$
\rho(\lambda)=x_2(\lambda)/y_2(\lambda)\ge c_\star+\delta/400.
$$

This is `original_spectral_escape`, with no conditional certificate premise left open.

Finally, for $0<\epsilon\le1/2$, if $1-C\ge\epsilon$, the first lower bound gives $G\ge h^2\epsilon^3$. If $B\ge\epsilon$ and $1-C<\epsilon$, then $C\ge1/2$ and the second gives $G\ge\epsilon^4/128$. Thus the escape shift is uniformly positive away from $B=0,C=1$, independently of $A$. A sequence with $\rho\to c_\star$ must satisfy $B\to0,C\to1$. Sufficiency and normalized plane rigidity are proved separately; neither is used in this necessity argument.
