# Formal verification scope

The Lean library formalizes the central mathematical claims with the hypotheses and quantified conclusions listed below. The 286 count is a declaration inventory, not a certification grade or number of discoveries.

| Mathematical item | Formal declaration(s) | Exact scope |
|---|---|---|
| Sampling probabilities and classical expectation | volume_probabilities_positive; volume_probabilities_normalized; volume_mean_classical | all six selected pairs; real orthogonal orbit of every positive ordered spectrum; original Schur trace |
| Attained orientation maximum | worstOrientationBest_attained | for each positive spectrum; does not mean the sharp ratio infimum is attained |
| Universal strict inequality | sharpMatrixComparison; normalizedWorst_strict | positive ordered spectrum, then existence of real orientation protecting all six pairs; not a per-matrix assertion |
| Exact infimum and limiting sharpness | sharp_constant_isGLB; sharp_constant_sInf; sharpness_arbitrarily_close; twoLevel_ratio_limit | infimum over the positive cone; not attained; matching (1,1,epsilon,epsilon) limit |
| Auxiliary geometric maximum and equality set | boundary_game_maximum; maximizing_frame_signed_orbit_iff; boundaryProjectorMaximizers_eq_canonicalSignedOrbitSet | all real orthonormal 4×2 frames; singular principal blocks excluded from the finite minimum, equivalently assigned infinity |
| Spectral sharpness and quantitative necessity | spectral_sharpness_iff; original_spectral_escape | exactly lambda3/lambda2 -> 0 and lambda4/lambda3 -> 1; no lambda2/lambda1 condition; original normalized max-min objective |
| Normalized plane rigidity | original_fraction_gap_signed_orbit_rigidity | both directions; literal original loss gap divided by classical mean; Frobenius distance to the explicit finite signed-coordinate orbit |

The complete index gives full namespace, source path and line. The module dependency map and all local source files are included. The three standard axioms reported by the public proof audit are propext, Classical.choice and Quot.sound.

Anthropic Claude independently rebuilt the Lean 4.30.0/Mathlib environment from source (2,686 jobs), re-audited all 286 public declarations, compiled central restatements and passed normal and fresh same-kernel leanchecker replay of the entire dependency closure. The supplied original logs support those review findings; this was AI review, not human peer review. Nanoda additionally checked the full exported proof closure using a distinct Rust implementation, only the same three permitted axioms, and explicit Nat/String extensions. See the checker report and export hash.

## Conventional and exact-computational ancillary scope

The generic abstract-projector representation Q=UUᵀ is a conventional spectral-theorem fact, not a dedicated declaration in this supplement. Original matrix/tail-plane statements construct their own frames. The complement-orbit identity and exact cardinality 48 are proved conventionally and checked by exhaustive exact algebraic-number arithmetic in scripts/check_ancillary_orbit.py; no new Lean declaration is claimed for them. proofs/ancillary_geometric_facts.md gives the explicit complement witness. Formalizing these optional APIs is deferred; it is not an unproved central premise.

No exact optimized finite-spectrum formula, world-priority statement, complex-field extension, general-dimensional assertion, algorithmic speedup or practical application is included in the formal scope. Statement fidelity and scholarly attribution require separate source-level review. 
