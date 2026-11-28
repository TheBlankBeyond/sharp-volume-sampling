# Scientific figure scope and reproduction

From the repository root, install requirements-plot.txt and run `python scripts/build_visualization.py`. This computes the actual original residuals with 100-digit Decimal arithmetic and regenerates every plot and table. Then run `python scripts/audit_final_figures.py` for the separately coded inverse-complement recomputation.

The example uses A = I − (1 − sqrt(epsilon)) Q0 and K = AᵀA = I − (1 − epsilon) Q0. Its spectrum is (1,1,epsilon,epsilon). The four displayed columns are actual vectors in R4, printed as coordinate lists rather than projected into a fictitious plane. Q0 is one of the 48 auxiliary extremal projectors.

All probabilities are det(KII)/e2, and all residuals are the original primal Schur-trace residual for the SELECTED pair. The rare pair {2,4} has the singular complementary limiting inverse block. The six probabilities sum to one and their weighted residual is the classical mean. No simulation or generative image model is used.

The fixed-plane ratio is a lower bound for the optimized worst-orientation ratio, not a claimed finite-epsilon optimizer or a fixed-spectrum formula. Its positive gap is resolved on a logarithmic scale. scripts/check_fixed_plane_curve.py also verifies exact rational identities proving the displayed fixed-plane minimum and its positive gap for 0<epsilon<=1; this is not an exact optimized-spectrum formula. No epsilon=0 matrix is plotted as admissible. The universal theorem and projector upper bound establish optimized sharpness. Real n=4, k=2 only; no per-matrix guarantee.

The main public graphic supplies the numerical example; social_1600x1000.png is the dedicated X/website summary. The numerical figure checks use separately coded complementary-inverse arithmetic. They do not constitute human academic peer review.
