import PriceOfChoosingTwo.OriginalPlaneComparison
import PriceOfChoosingTwo.ProjectorStability

/-! Original normalized near-maximality versus Frobenius distance to the
complete actual boundary maximizing-projector set. The finite signed orbit
identification is a separate obligation. -/
namespace PriceOfChoosingTwo

theorem original_near_maximal_projector_stability (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2/lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3/lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => normalizedWorst (lam n)-orientedNormalized (lam n) (V n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => projectorMaximizerDistance (boundaryProjector (tailFrame (V n))))
      Filter.atTop (nhds 0) := by
  have hvalue := normalized_orientation_boundary_iff lam hlam V hV hgap htail
  have hgeometry := boundary_game_projector_stability
    (fun n => (⟨tailFrame (V n),tailFrame_orthonormal (V n) (hV n)⟩ : OrthonormalBoundaryFrame))
  simpa only [frameBoundaryGame,frameProjector] using hvalue.trans hgeometry

#print axioms original_near_maximal_projector_stability

end PriceOfChoosingTwo
