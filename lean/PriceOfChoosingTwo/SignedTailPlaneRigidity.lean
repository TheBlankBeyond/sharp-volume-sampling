import PriceOfChoosingTwo.TailPlaneRigidity
import PriceOfChoosingTwo.OrbitConverse

/-! Original tail-plane rigidity with the explicitly finite signed-coordinate
orbit of the canonical real projector, in Frobenius infimum distance. -/
namespace PriceOfChoosingTwo

theorem boundaryProjectorMaximizers_eq_canonicalSignedOrbitSet :
    boundaryProjectorMaximizers=canonicalSignedOrbitSet := by
  rw [boundaryProjectorMaximizers_eq_signedOrbit]
  ext Q
  exact signedCoordinateOrbit_iff_mem Q

noncomputable def canonicalSignedOrbitDistance (Q : Mat4) : ℝ :=
  Metric.infDist Q canonicalSignedOrbitSet

theorem projectorMaximizerDistance_eq_canonicalSignedOrbitDistance (Q : Mat4) :
    projectorMaximizerDistance Q=canonicalSignedOrbitDistance Q := by
  unfold projectorMaximizerDistance canonicalSignedOrbitDistance
  rw [boundaryProjectorMaximizers_eq_canonicalSignedOrbitSet]

theorem boundary_frame_canonical_orbit_iff (U : BoundaryFrame) (hU : U.transpose*U=1) :
    boundaryGameValue U hU=gamma ↔ boundaryProjector U ∈ canonicalSignedOrbitSet :=
  (maximizing_frame_signed_orbit_iff U hU).trans (signedCoordinateOrbit_iff_mem _)

/-- Frozen C09 with the exact real signed-coordinate orbit and the actual
original normalized best-pair loss. Both implications are proved. -/
theorem original_tail_plane_signed_orbit_rigidity (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2/lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3/lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => normalizedWorst (lam n)-orientedNormalized (lam n) (V n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => canonicalSignedOrbitDistance (boundaryProjector (tailFrame (V n))))
      Filter.atTop (nhds 0) := by
  simpa only [projectorMaximizerDistance_eq_canonicalSignedOrbitDistance] using
    original_near_maximal_projector_stability lam hlam V hV hgap htail

theorem normalized_optimality_gap_fraction (lam : Fin 4 → ℝ) (V : Mat4) :
    normalizedWorst lam-orientedNormalized lam V =
      (worstOrientationBest lam-bestPair (orbitKernel lam V))/classicalY lam := by
  unfold normalizedWorst orientedNormalized
  ring

/-- The exact manuscript fraction form of C09's normalized optimality gap. -/
theorem original_fraction_gap_signed_orbit_rigidity (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2/lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3/lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n =>
      (worstOrientationBest (lam n)-bestPair (orbitKernel (lam n) (V n)))/classicalY (lam n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => canonicalSignedOrbitDistance (boundaryProjector (tailFrame (V n))))
      Filter.atTop (nhds 0) := by
  simpa only [normalized_optimality_gap_fraction] using
    original_tail_plane_signed_orbit_rigidity lam hlam V hV hgap htail

#print axioms boundaryProjectorMaximizers_eq_canonicalSignedOrbitSet
#print axioms boundary_frame_canonical_orbit_iff
#print axioms original_tail_plane_signed_orbit_rigidity
#print axioms original_fraction_gap_signed_orbit_rigidity

end PriceOfChoosingTwo
