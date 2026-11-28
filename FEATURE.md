# The Price of Choosing Two

*Preliminary finding · The Blank Beyond*

Suppose a matrix has four columns, and you are allowed to keep only two.

The discarded columns still matter. You can try to reconstruct them from the span of the pair you kept, then measure how much information was lost. Some pairs do this well. Others leave a large error.

One way to choose is to inspect every pair and take the best. Another is to sample a pair at random, favoring columns that span a larger area. This second method, called **volume sampling**, rewards pairs that point in sufficiently different directions.

The best pair can never have more error than the average of randomly selected pairs. But how much better must it be?

That question becomes more interesting when we fix the eigenvalues of its Gram matrix, which records the columns' inner products, and vary the arrangement. The eigenvalues constrain its overall structure, while the arrangement controls how that structure is distributed among its columns. We ask for the arrangement that makes even the best pair perform as poorly as possible.

For real four-column matrices in the setting studied here, the exact comparison has a surprisingly compact answer:

$$
c_\star=\frac{3+\sqrt5}{6}=0.872677996\ldots.
$$

For every positive spectrum, there is an arrangement in which the best pair's error is **strictly more than 87.2677996%** of the volume-sampling mean error. This constant cannot be increased. Suitable spectra bring the worst-arrangement ratio arbitrarily close to it.

The order of the choices is essential: **fix the eigenvalues, choose the worst arrangement, then choose its best pair**. The percentage is not a guarantee for every individual matrix. With the same eigenvalues, a different arrangement can let the best pair perform much better.

![Four actual columns, their six pair probabilities and errors, and the positive gap to the sharp constant.](figures/public_discovery_graphic.svg)

## Six choices, unequal chances

Four columns give six possible pairs: 1–2, 1–3, 1–4, 2–3, 2–4 and 3–4. Volume sampling assigns each a probability proportional to the square of the area spanned by its two columns. It favors diversity, but it does not simply choose the pair with the smallest reconstruction error.

The graphic shows an explicit example with spectrum $(1,1,0.001,0.001)$. The volume-sampling mean error is approximately **0.00598207**. The best pair's error is approximately **0.00522240**, giving a ratio near **0.87301**. One rare pair has a much larger error and makes a visible contribution to the average.

These numbers come from a specified matrix and reproducible calculations. The illustrated arrangement approaches the extremal geometry; it is not claimed to be the optimizer at this particular positive spectrum. Its curve is a lower bound on the worst-arrangement ratio, rather than a formula for that ratio.

The distinction matters. The theorem describes an optimization over all arrangements, not just the plotted example.

## A limit that no positive spectrum reaches

The sharp constant is approached as two eigenvalues become small compared with the leading two. The small eigenvalues must also become nearly equal to each other. The simplest example is

$$
(1,1,\varepsilon,\varepsilon),\qquad\varepsilon\downarrow0.
$$

Every positive value of $\varepsilon$ stays strictly above the boundary in the optimized comparison. The ratio tends to the boundary as the matrix leaves the positive-definite class; no positive spectrum attains it.

A conventional plot can hide this distinction: a curve can look as though it has reached a line long before it has. The logarithmic gap plot resolves the difference. Every displayed gap remains positive.

The result also identifies the geometry forced by approaching the boundary. In an auxiliary problem about real two-dimensional planes in four-dimensional space, the maximum is $3+\sqrt5$. Exactly **48 projectors** attain it. They describe equivalent planes obtained by changing coordinate signs and relabeling coordinates.

Under the sharp spectral regime, arrangements whose errors are nearly worst possible, measured relative to the volume-sampling mean, must approach this finite family. Conversely, approaching that family makes their normalized performance nearly worst possible. This is the rigidity statement: the limiting pattern is constrained, rather than one convenient example among unrelated alternatives.

## What the contribution adds

Volume sampling, its mean-error identity, and the inverse-submatrix formulation are established mathematics. So is the mechanism that relates nearly singular column-selection examples to an extremal plane problem. The work of Osinsky and Kozyrev–Osinsky supplies important precedents.

The extremal construction itself also has a published precedent. It belongs to the three-block family in [Bonan Sun's paper](https://arxiv.org/abs/2611.34506v1), which studies a spectral-norm objective. Choosing the weights in that family gives the inverse-Frobenius value $3+\sqrt5$. That provides the lower-bound construction; it does not establish that no other real frame can do better, or classify every equality case.

The proposed contribution is the matching global bound and complete equality classification, the strict comparison for every positive four-spectrum, and the necessary and sufficient spectral conditions and normalized plane rigidity. This is a restricted-dimensional contribution to [Simons Workshop Problem 4.7](https://arxiv.org/abs/2602.05394v3), not a solution of its general form.

It gives no new selection algorithm, computational speedup, or demonstrated practical advantage. It also does not give an exact formula for every fixed spectrum. Its value is a precise mathematical boundary and an explanation of when that boundary can be approached.

## How it was checked

The research was conducted through AI systems under human editorial direction at The Blank Beyond. OpenAI Codex was used for investigation, discovery, proof development, computational checks, Lean formalization and writing. Anthropic Claude independently reviewed the mathematics, including a blind stage, and rebuilt the formal proof environment from source.

The central claims have Lean proofs. A separately implemented checker, nanoda, also accepted the exported proof terms and their dependency closure, permitting only the three documented standard foundational axioms. These checks concern mathematical correctness within the formal statements. They do not establish scholarly priority.

No independent human academic peer review has taken place. The manuscript, proof sources, exact certificates, data, reproduction instructions and research limitations accompany this preliminary finding.

Four columns and six pairs make a small problem. The answer still requires care about what is fixed, what is optimized, and what happens at a limit. Here, those choices determine both an exact constant and the geometry behind it.

*Discovery is far from over.*

<details>
<summary>Technical note: the exact comparison</summary>

Let $K$ be a real symmetric positive-definite $4\times4$ Gram matrix. For a two-element coordinate set $I$, define

$$
R_I(K)=\operatorname{Tr}\bigl(K-K_{:,I}K_{I,I}^{-1}K_{I,:}\bigr).
$$

This is squared Frobenius reconstruction error when $K=A^\top A$ and the columns of $A$ are projected onto the selected span. Volume sampling uses $p_I=\det(K_{I,I})/e_2(\lambda)$, with mean $y_2(\lambda)=3e_3(\lambda)/e_2(\lambda)$. For ordered positive eigenvalues,

$$
x_2(\lambda)=\max_{V\in O(4)}\min_{|I|=2}R_I(V^\top\operatorname{diag}(\lambda)V).
$$

Then $x_2/y_2>c_\star$ for every positive spectrum, while its infimum over those spectra is $c_\star$. A sequence approaches the infimum exactly when $\lambda_3/\lambda_2\to0$ and $\lambda_4/\lambda_3\to1$. There is no condition on $\lambda_2/\lambda_1$.

For the plane statement, under those spectral conditions, the normalized difference between $x_2$ and an arrangement's best-pair error tends to zero exactly when its bottom-two spectral projector approaches the 48-element signed-coordinate orbit in Frobenius distance. This need not mean convergence to one fixed member of the orbit.

The formal geometric statements use orthonormal frames. Representing every abstract rank-two orthogonal projector by such a frame is a conventional spectral-theorem step. The complement-orbit identity and the exact count of 48 are conventionally and computationally checked ancillary facts, rather than dedicated Lean declarations.

</details>

[Academic manuscript](manuscript/main.pdf) · [Formal scope](verification/FORMAL_SCOPE.md) · [Limitations and AI disclosures](LIMITATIONS_AND_AI_DISCLOSURES.md) · [Reproduction](README.md)
