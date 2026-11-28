# Ancillary geometric facts and their verification scope

These conventional facts clarify the written projector statement. They are not hidden premises of the original-matrix comparison or normalized plane theorem, which construct their own orthonormal tail frames. No dedicated new Lean declaration is claimed here.

**Abstract representation.** A real symmetric idempotent rank-two matrix has an orthonormal eigenbasis, with exactly two eigenvalues equal to one and the others zero. Taking those two eigenvectors as columns of U gives UᵀU=I₂ and Q=UUᵀ. Conversely such a U gives a symmetric idempotent rank-two projector. This is the ordinary finite-dimensional spectral theorem. The formal boundary library is stated for U; the conventional theorem transfers it to arbitrary abstract Q by this representation.

**Complement.** For the displayed canonical Q₀, define σ=(1,0,3,2) in zero-based indexing and δ=(1,−1,−1,1). Then

$$
(I-Q_0)_{ij}=\delta_i\delta_j(Q_0)_{\sigma(i),\sigma(j)}.
$$

The exact certificate `scripts/check_ancillary_orbit.py` checks all 16 entries in an algebraic number field. Since the signed-permutation action fixes the identity and is a group action, membership of I−Q₀ in the orbit implies equality of the two generated orbits.

**Cardinality.** The script enumerates all 24 permutations and 16 sign vectors, hence the entire 384-element signed-coordinate action. Equality of the resulting matrices is decided exactly in Q(√5,√(5√5−11)), without floating tolerances. There are exactly 48 distinct projectors. It also checks idempotence, trace two, all six specified principal minors, five finite inverse traces equal to 3+√5 and the singular {1,3} block. This is an exhaustive finite certificate for the explicit orbit, not an enumeration over all real projectors. Global optimality and the complete equality classification come from the conventional and Lean frame theorems.

Run `python scripts/check_ancillary_orbit.py` after installing the core requirements. The source uses no numerical search. Its scope is exact computation plus the conventional argument above; it is not promoted to a Lean proof.
