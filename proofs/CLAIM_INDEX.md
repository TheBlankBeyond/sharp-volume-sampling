# Central claim and proof index

Definitions and exact quantifiers are in ../THEOREM_STATEMENTS.md; the complete conventional proof is ../manuscript/main.tex and its built PDF. All declarations below are in namespace PriceOfChoosingTwo. Supporting local Lean modules are included under ../lean/; the declaration CSV supplies exact source lines, and the module JSON gives dependencies.

| Claim | Conventional proof | Main formal declarations |
|---|---|---|
| A — classical volume expectation and attained orientation maximum | §1, eq.(1) and compactness explanation; standard references explicitly credited | volume_mean_classical; volume_probabilities_normalized; worstOrientationBest_attained |
| B — universal strict inequality and exact infimum | §2 protecting orientation, Lemma2, exact interior/endpoint denominator identities and branch positivity; Appendix exact coefficient tables. Sharpness part completed in §3 | sharpMatrixComparison; normalizedWorst_strict; sharp_constant_isGLB; sharp_constant_sInf |
| C — matching limiting family | §3 sharpness proof following the boundary game and upper-bound lemma | twoLevel_ratio_limit; sharpness_arbitrarily_close |
| D — auxiliary global maximum and equality orbit | §3 weighted complementary products and boundary-game proof, including equality reconstruction; ancillary count/complement in ancillary_geometric_facts.md | boundary_game_maximum; maximizing_frame_signed_orbit_iff |
| E — necessary and sufficient spectral sharpness | §4 theorem and proof, including chart escape bound, its positivity estimates and boundary uniformity. quantitative_escape.md prints the full scalar translation | spectral_sharpness_iff; original_spectral_escape |
| F — normalized plane rigidity | §4 second part and compactness/uniform comparison proof; original normalized loss, not trace normalization | original_fraction_gap_signed_orbit_rigidity |

No exact optimized finite-spectrum formula is claimed or used. check_fixed_plane_curve.py concerns one fixed plane used for the illustration, not an optimized finite-spectrum formula. Abstract-projector representation is a conventional spectral-theorem fact; exact orbit count/complement checks are ancillary and have no dedicated Lean declarations. See ../verification/FORMAL_SCOPE.md.
