import PriceOfChoosingTwo.PlaneStability
import Mathlib.Analysis.Matrix.Normed

/-! Frobenius-distance stability of the actual boundary maximizing projector
set. A finite signed-coordinate orbit identification is not assumed here. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000

/-- The metric on real 4-by-4 projectors in this module is Frobenius. -/
noncomputable instance projectorFrobeniusNormedAddCommGroup : NormedAddCommGroup Mat4 :=
  Matrix.frobeniusNormedAddCommGroup

noncomputable def frameProjector (U : OrthonormalBoundaryFrame) : Mat4 := boundaryProjector U.val

theorem frameProjector_continuous : Continuous frameProjector := by
  unfold frameProjector boundaryProjector
  fun_prop

theorem boundaryGame_eq_of_projector_eq (U V : OrthonormalBoundaryFrame)
    (hQ : frameProjector U=frameProjector V) : frameBoundaryGame U=frameBoundaryGame V := by
  unfold frameBoundaryGame boundaryGameValue boundaryNonsingularPairs boundaryInverseTrace
  change boundaryProjector U.val=boundaryProjector V.val at hQ
  simp only [hQ]

def boundaryProjectorMaximizers : Set Mat4 := frameProjector '' boundaryFrameMaximizers

theorem boundaryProjectorMaximizers_nonempty : boundaryProjectorMaximizers.Nonempty :=
  boundaryFrameMaximizers_nonempty.image frameProjector

theorem boundaryProjectorMaximizers_isCompact : IsCompact boundaryProjectorMaximizers :=
  boundaryFrameMaximizers_isClosed.isCompact.image frameProjector_continuous

theorem boundaryProjectorMaximizers_isClosed : IsClosed boundaryProjectorMaximizers :=
  boundaryProjectorMaximizers_isCompact.isClosed

theorem frameProjector_mem_maximizers_iff (U : OrthonormalBoundaryFrame) :
    frameProjector U ∈ boundaryProjectorMaximizers ↔ frameBoundaryGame U=gamma := by
  constructor
  · rintro ⟨V,hV,hQ⟩
    have hh := boundaryGame_eq_of_projector_eq U V hQ.symm
    exact hh.trans hV
  · intro hU
    exact ⟨U,hU,rfl⟩

noncomputable def projectorMaximizerDistance (Q : Mat4) : ℝ := Metric.infDist Q boundaryProjectorMaximizers

theorem projectorMaximizerDistance_continuous : Continuous projectorMaximizerDistance :=
  Metric.continuous_infDist_pt _

theorem projectorMaximizerDistance_zero_iff (U : OrthonormalBoundaryFrame) :
    projectorMaximizerDistance (frameProjector U)=0 ↔ frameBoundaryGame U=gamma := by
  rw [← frameProjector_mem_maximizers_iff]
  exact (boundaryProjectorMaximizers_isClosed.mem_iff_infDist_zero
    boundaryProjectorMaximizers_nonempty).symm

theorem boundary_game_projector_escape (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ U : OrthonormalBoundaryFrame,
      gamma-eta < frameBoundaryGame U → projectorMaximizerDistance (frameProjector U) < delta := by
  let F : Set OrthonormalBoundaryFrame := {U | delta ≤ projectorMaximizerDistance (frameProjector U)}
  have hdist : Continuous (fun U : OrthonormalBoundaryFrame =>
      projectorMaximizerDistance (frameProjector U)) :=
    projectorMaximizerDistance_continuous.comp frameProjector_continuous
  have hclosed : IsClosed F := isClosed_le continuous_const hdist
  have hcompact : IsCompact F := hclosed.isCompact
  by_cases hne : F.Nonempty
  · obtain ⟨V,hV,hmax⟩ := hcompact.exists_isMaxOn hne frameBoundaryGame_continuous.continuousOn
    have hle : frameBoundaryGame V ≤ gamma := boundary_game_value_le V.val V.property
    have hlt : frameBoundaryGame V < gamma := by
      by_contra hnot
      have heq : frameBoundaryGame V=gamma := le_antisymm hle (le_of_not_gt hnot)
      have hzero := (projectorMaximizerDistance_zero_iff V).mpr heq
      change delta ≤ projectorMaximizerDistance (frameProjector V) at hV
      rw [hzero] at hV
      linarith
    refine ⟨gamma-frameBoundaryGame V,sub_pos.mpr hlt,?_⟩
    intro U hnear
    by_contra hnot
    have hU : U ∈ F := le_of_not_gt hnot
    have hh := hmax hU
    change frameBoundaryGame U ≤ frameBoundaryGame V at hh
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro U hnear
    by_contra hnot
    exact hne ⟨U,le_of_not_gt hnot⟩

theorem projector_distance_value_escape (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ U : OrthonormalBoundaryFrame,
      projectorMaximizerDistance (frameProjector U) < eta → |frameBoundaryGame U-gamma| < delta := by
  let F : Set OrthonormalBoundaryFrame := {U | delta ≤ |frameBoundaryGame U-gamma|}
  have hdist : Continuous (fun U : OrthonormalBoundaryFrame =>
      projectorMaximizerDistance (frameProjector U)) :=
    projectorMaximizerDistance_continuous.comp frameProjector_continuous
  have hclosed : IsClosed F := isClosed_le continuous_const (frameBoundaryGame_continuous.sub continuous_const).abs
  have hcompact : IsCompact F := hclosed.isCompact
  by_cases hne : F.Nonempty
  · obtain ⟨V,hV,hmin⟩ := hcompact.exists_isMinOn hne hdist.continuousOn
    have hnonneg : 0 ≤ projectorMaximizerDistance (frameProjector V) := Metric.infDist_nonneg
    have hpos : 0 < projectorMaximizerDistance (frameProjector V) := by
      by_contra hnot
      have hzero : projectorMaximizerDistance (frameProjector V)=0 :=
        le_antisymm (le_of_not_gt hnot) hnonneg
      have heq := (projectorMaximizerDistance_zero_iff V).mp hzero
      change delta ≤ |frameBoundaryGame V-gamma| at hV
      rw [heq,sub_self,abs_zero] at hV
      linarith
    refine ⟨projectorMaximizerDistance (frameProjector V),hpos,?_⟩
    intro U hnear
    by_contra hnot
    have hU : U ∈ F := le_of_not_gt hnot
    have hh := hmin hU
    change projectorMaximizerDistance (frameProjector V) ≤ projectorMaximizerDistance (frameProjector U) at hh
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro U hnear
    by_contra hnot
    exact hne ⟨U,le_of_not_gt hnot⟩

/-- Actual projector-space stability in Frobenius distance, with the equality
set defined as all actual boundary maximizing projectors. -/
theorem boundary_game_projector_stability (U : ℕ → OrthonormalBoundaryFrame) :
    Filter.Tendsto (fun n => frameBoundaryGame (U n)) Filter.atTop (nhds gamma) ↔
    Filter.Tendsto (fun n => projectorMaximizerDistance (frameProjector (U n)))
      Filter.atTop (nhds 0) := by
  constructor
  · intro hlim
    apply Metric.tendsto_nhds.mpr
    intro delta hdelta
    obtain ⟨eta,heta,hescape⟩ := boundary_game_projector_escape delta hdelta
    have hh := hlim.eventually (eventually_gt_nhds (by linarith : gamma-eta < gamma))
    filter_upwards [hh] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show
      0 ≤ projectorMaximizerDistance (frameProjector (U n)) from Metric.infDist_nonneg)]
    exact hescape (U n) hn
  · intro hlim
    apply Metric.tendsto_nhds.mpr
    intro delta hdelta
    obtain ⟨eta,heta,hescape⟩ := projector_distance_value_escape delta hdelta
    have hh := hlim.eventually (eventually_lt_nhds heta)
    filter_upwards [hh] with n hn
    rw [Real.dist_eq]
    exact hescape (U n) hn

#print axioms boundaryGame_eq_of_projector_eq
#print axioms boundaryProjectorMaximizers_isCompact
#print axioms boundary_game_projector_stability

end PriceOfChoosingTwo
