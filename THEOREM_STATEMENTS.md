# Real Four-by-Two Volume Sampling: Problem and Proposed Claims

## 1. Notation and admissible objects

For a positive integer $d$, let $[d]=\{1,\ldots,d\}$, let $I_d$ be the identity matrix, and let
$$
O(d)=\{V\in\mathbb R^{d\times d}:V^\top V=I_d\}.
$$
For a real matrix $M$, write $M^\top$ for its transpose, $\operatorname{tr}(M)$ for its trace when square, and
$$
\|M\|_F=\left(\sum_{i,j}M_{ij}^{,2}\right)^{1/2}
$$
for its Frobenius norm. For index sets $I,J$, $K_{I,J}$ is the submatrix with rows in $I$ and columns in $J$, listed in increasing order; a colon denotes all indices. All inverses below are ordinary inverses on nonsingular matrices.

For $\lambda=(\lambda_1,\ldots,\lambda_d)$, define
$$
e_j(\lambda)=\sum_{\substack{J\subseteq[d]\\|J|=j}}\ \prod_{i\in J}\lambda_i,
\qquad e_0(\lambda)=1.
$$
A sum over no subsets is zero. Write $\operatorname{diag}(\lambda)$ for the diagonal matrix with diagonal $\lambda$.

The proposed results concern real symmetric positive definite $4\times4$ matrices $K$:
$$
K^\top=K,\qquad v^\top Kv>0\quad\text{for every }v\in\mathbb R^4\setminus\{0\}.
$$
The admissible spectra form
$$
\Lambda=\{\lambda\in\mathbb R^4:\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4>0\}.
$$
Repeated eigenvalues are allowed. No trace, determinant, or other scale normalization is imposed. For $\lambda\in\Lambda$ and $V\in O(4)$, put
$$
K(\lambda,V)=V^\top\operatorname{diag}(\lambda)V.
$$
The six possible samples are
$$
\mathcal S_2=\{\{1,2\},\{1,3\},\{1,4\},\{2,3\},\{2,4\},\{3,4\}\}.
$$

## 2. Volume sampling and column subset selection

For $K=K(\lambda,V)$ and $I\in\mathcal S_2$, define the approximation and trace loss
$$
\widehat K_I=K_{:,I}K_{I,I}^{-1}K_{I,:},
\qquad R_I(K)=\operatorname{tr}(K-\widehat K_I).
$$
Every $K_{I,I}$ here is positive definite. If $K=A^\top A$, the loss is the sum of squared distances of all four columns of $A$ from the span of its two selected columns.

Ordinary size-two volume sampling assigns
$$
p_I(K)=\frac{\det K_{I,I}}{e_2(\lambda)},\qquad I\in\mathcal S_2.
$$
Its expected loss and the optimal two-column loss for a fixed matrix are
$$
\mu_2(K)=\sum_{I\in\mathcal S_2}p_I(K)R_I(K),
\qquad r_2(K)=\min_{I\in\mathcal S_2}R_I(K).
$$
Define the spectral benchmark
$$
y_2(\lambda)=\frac{3e_3(\lambda)}{e_2(\lambda)}
$$
and the fixed-spectrum worst-orientation objective
$$
x_2(\lambda)=\max_{V\in O(4)}\ r_2(K(\lambda,V))
=\max_{V\in O(4)}\ \min_{I\in\mathcal S_2}R_I(K(\lambda,V)).
$$
Thus the spectrum is fixed first, the orientation is maximized second, and the pair is minimized last. Put
$$
\rho(\lambda)=\frac{x_2(\lambda)}{y_2(\lambda)},\qquad
c_\star=\frac{3+\sqrt5}{6},\qquad \gamma=3+\sqrt5.
$$

## 3. Background question: Simons Workshop Problem 4.7

Source: Noah Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3 (2026), Problem 4.7, "Clarifying relations between volume sampling and optimal subset selection." Mark Fornace is the named scribe for this problem.

[Source document](https://arxiv.org/abs/2602.05394v3).

In the following original statement, $k\text{-}\mathrm{DPP}(K)$ denotes the distribution on $k$-element coordinate subsets with probabilities $\det K_{\mathcal I,\mathcal I}/e_k(\lambda)$, for a positive definite $n\times n$ matrix with spectrum $\lambda$ and $1\le k\le n$. The source's citation to Guruswami and Sinop is retained as [GS2012].

**Original problem statement (typesetting normalized):**

Consider $n$ positive real numbers $\lambda$, and consider the set of all $n\times n$ orthonormal matrices $S$. Prove a tightness bound(s) between the (1) trace error of the optimal column subset selection of the worst case matrix $K$ possessing eigenvalues $\lambda$:
$$
x_k(\lambda):=
\max_{V\in S}\ \min_{\substack{\mathcal I\subset[n]\\|\mathcal I|=k}}
\left.\operatorname{tr}\!\left(K-K_{:,\mathcal I}K_{\mathcal I,\mathcal I}^{-1}K_{\mathcal I,:}\right)
\right|_{K=V^\top\operatorname{diag}(\lambda)V}
$$
and (2) the objective yielded by volume sampling any such $K$:
$$
\begin{aligned}
y_k(\lambda)&:=
\left.\left(\mathbb E_{\mathcal I\sim k\text{-}\mathrm{DPP}(K)}
\operatorname{tr}\!\left(K-K_{:,\mathcal I}K_{\mathcal I,\mathcal I}^{-1}K_{\mathcal I,:}\right)\right)
\right|_{K=\operatorname{diag}(\lambda)}\\
&=(k+1)\frac{e_{k+1}(\lambda)}{e_k(\lambda)},
\end{aligned}
$$
which is dependent on $\lambda$ alone in terms of the elementary symmetric polynomials $e_k$ [GS2012].

[GS2012] Venkatesan Guruswami and Ali Kemal Sinop, *Optimal Column-Based Low-Rank Matrix Reconstruction*, SODA 2012; arXiv:1104.1732.

## 4. Claim A: sampling identity and attained orientation maximum

For every $\lambda\in\Lambda$ and every $V\in O(4)$, with $K=K(\lambda,V)$,
$$
p_I(K)>0\quad(I\in\mathcal S_2),\qquad
\sum_{I\in\mathcal S_2}p_I(K)=1,\qquad
\mu_2(K)=y_2(\lambda).
$$
For every $\lambda\in\Lambda$, the maximum defining $x_2(\lambda)$ is attained: there is $V\in O(4)$ such that $x_2(\lambda)=r_2(K(\lambda,V))$.

## 5. Claim B: universal strict inequality and sharp infimum

For every $\lambda\in\Lambda$,
$$
x_2(\lambda)>c_\star y_2(\lambda).
$$
Equivalently, the quantified inequality asserts
$$
\forall\lambda\in\Lambda\ \exists V\in O(4)\ \forall I\in\mathcal S_2,
\qquad R_I(K(\lambda,V))>c_\star y_2(\lambda).
$$
The exact infimum is
$$
\inf_{\lambda\in\Lambda}\rho(\lambda)=c_\star.
$$
There is no $\lambda\in\Lambda$ for which $\rho(\lambda)=c_\star$.

## 6. Claim C: matching limiting attainment

For $0<\varepsilon\le1$, let
$$
\lambda_\varepsilon=(1,1,\varepsilon,\varepsilon).
$$
Then
$$
\lim_{\varepsilon\downarrow0}\rho(\lambda_\varepsilon)=c_\star.
$$
This is limiting attainment of the infimum over positive spectra. No matrix with a zero eigenvalue is included in the original admissible class.

## 7. Auxiliary geometric objects and equality orbit

Let
$$
\mathcal P_2=\{Q\in\mathbb R^{4\times4}:Q^\top=Q,\ Q^2=Q,\ \operatorname{rank}Q=2\}
$$
be the real rank-two orthogonal projectors. An orthonormal frame is a real $4\times2$ matrix $U$ with $U^\top U=I_2$; its projector is $Q=UU^\top$.

For $Q\in\mathcal P_2$, put
$$
\mathcal J_+(Q)=\{J\in\mathcal S_2:\det Q_{J,J}>0\},\qquad
B(Q)=\min_{J\in\mathcal J_+(Q)}\operatorname{tr}(Q_{J,J}^{-1}).
$$
The set $\mathcal J_+(Q)$ is nonempty. A singular principal block is assigned payoff $+\infty$, so it is omitted from this finite minimum; no generalized inverse is substituted.

For distinct $i,j\in[4]$, define the unordered-pair coordinate
$$
q_{ij}=q_{ji}=\det Q_{\{i,j\},\{i,j\}}.
$$
For $Q=UU^\top$, these are also the squared two-row determinants $(\det U_{\{i,j\},:})^2$.

Define
$$
z=\frac{3-\sqrt5}{4},\qquad \eta=\sqrt5-2,
\qquad
U_0=\begin{pmatrix}
\sqrt{2z}&0\\
\sqrt{\eta/2}&1/\sqrt2\\
\sqrt{2z}&0\\
-\sqrt{\eta/2}&1/\sqrt2
\end{pmatrix},\qquad Q_0=U_0U_0^\top.
$$
Let $D$ range over all diagonal matrices $\operatorname{diag}(s_1,s_2,s_3,s_4)$ with each $s_i\in\{-1,1\}$, and let $\Pi$ range over all $4\times4$ coordinate permutation matrices. Define the finite set
$$
\mathcal E=\{D\Pi Q_0\Pi^\top D:D,\Pi\text{ as specified}\}.
$$
For any real $4\times4$ matrix $Q$, define
$$
d_F(Q,\mathcal E)=\min_{P\in\mathcal E}\|Q-P\|_F.
$$

## 8. Claim D: auxiliary maximum, extremizer and complete equality cases

The auxiliary geometric optimization has the attained value
$$
\max_{Q\in\mathcal P_2}B(Q)=\gamma.
$$
For every $Q\in\mathcal P_2$,
$$
B(Q)=\gamma\quad\Longleftrightarrow\quad Q\in\mathcal E.
$$
Equivalently, equality holds exactly when, after a permutation of the four coordinate labels,
$$
(q_{12},q_{13},q_{14},q_{23},q_{24},q_{34})=(z,0,z,z,\eta,z).
$$
The permutation here acts on the four coordinates, and consequently on their pairs; it is not an arbitrary permutation of six unrelated entries.

The displayed $U_0$ satisfies $U_0^\top U_0=I_2$, and $B(Q_0)=\gamma$. Its block with $J=\{1,3\}$ is singular. Its other five principal two-by-two blocks are nonsingular and each has inverse trace $\gamma$.

The additional orbit identity asserted is
$$
\{D\Pi(I_4-Q_0)\Pi^\top D:D,\Pi\text{ as specified}\}=\mathcal E.
$$
Equality in this auxiliary projector problem is attained. It is distinct from the nonattainment assertion for $\rho$ on positive spectra. The equality classification specifies projectors, not a unique orthonormal frame or full eigenbasis.

## 9. Claim E: necessary and sufficient spectral sharpness conditions

For every sequence $(\lambda^{(m)})_{m\ge1}$ in $\Lambda$,
$$
\rho(\lambda^{(m)})\longrightarrow c_\star
\quad\Longleftrightarrow\quad
\left(
\frac{\lambda^{(m)}_3}{\lambda^{(m)}_2}\longrightarrow0
\quad\text{and}\quad
\frac{\lambda^{(m)}_4}{\lambda^{(m)}_3}\longrightarrow1
\right).
$$
No condition on the limiting ratio of the two largest eigenvalues is imposed.

## 10. Claim F: normalized plane rigidity

Let $(\lambda^{(m)})_{m\ge1}$ be any sequence in $\Lambda$ satisfying both spectral limits in Claim E. Let $(V_m)_{m\ge1}$ be any sequence in $O(4)$, and set
$$
K_m=V_m^\top\operatorname{diag}(\lambda^{(m)})V_m,\qquad
Q_m=V_m^\top\operatorname{diag}(0,0,1,1)V_m.
$$
Then
$$
\frac{x_2(\lambda^{(m)})-r_2(K_m)}{y_2(\lambda^{(m)})}\longrightarrow0
\quad\Longleftrightarrow\quad
d_F(Q_m,\mathcal E)\longrightarrow0.
$$
Here $Q_m$ projects onto the span of the eigenvectors assigned to the two smallest eigenvalues by the chosen ordered diagonalization. The spectral conditions ensure $\lambda^{(m)}_2>\lambda^{(m)}_3$ eventually. From that point onward, $Q_m$ is the uniquely defined bottom-two spectral projector of $K_m$, independent of the basis chosen within each spectral subspace. The same assertion therefore applies intrinsically to every sequence of real positive definite $K_m$ with the specified ordered spectra.

The normalization in the left-hand limit is exactly $y_2(\lambda^{(m)})$. The right-hand limit is distance to the finite projector orbit $\mathcal E$; it does not require convergence of a chosen full eigenbasis.
