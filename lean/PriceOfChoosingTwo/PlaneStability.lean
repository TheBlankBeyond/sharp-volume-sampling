import PriceOfChoosingTwo.RealizedPayoffs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FunProp

/-! Actual boundary-game stability on the real orthonormal frame domain.
This module does not assume continuity of the singular-block game. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The finite coordinate sup metric, compatible with the matrix product topology. -/
noncomputable instance boundaryFrame_pseudoMetricSpace : PseudoMetricSpace BoundaryFrame :=
  inferInstanceAs (PseudoMetricSpace (Fin 4 → Fin 2 → ℝ))

noncomputable def planeRegularized (U : BoundaryFrame) (eps : ℝ) : Mat4 :=
  boundaryProjector U + eps • (1 : Mat4)

noncomputable def planeRegularizedGame (U : BoundaryFrame) (eps : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (inversePairPayoff (planeRegularized U eps))

theorem boundary_projector_posSemidef (U : BoundaryFrame) : (boundaryProjector U).PosSemidef := by
  simpa [boundaryProjector,Matrix.conjTranspose] using Matrix.posSemidef_self_mul_conjTranspose U

theorem planeRegularized_posDef (U : BoundaryFrame) (eps : ℝ) (he : 0 < eps) :
    (planeRegularized U eps).PosDef := by
  exact Matrix.PosDef.posSemidef_add (boundary_projector_posSemidef U) (Matrix.PosDef.one.smul he)

theorem planeRegularized_block (U : BoundaryFrame) (eps : ℝ) (i : Fin 6) :
    (planeRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i) =
      (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i) + eps • (1 : Mat2) := by
  unfold planeRegularized
  change (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i) +
    eps • ((1 : Mat4).submatrix (pairEmbedding i) (pairEmbedding i)) = _
  rw [boundary_pair_identity]

theorem boundary_game_pos (U : BoundaryFrame) (hU : U.transpose*U=1) :
    0 < boundaryGameValue U hU := by
  unfold boundaryGameValue
  apply (Finset.lt_inf'_iff _).mpr
  intro i hi
  have hdet : 0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det := by
    simpa only [boundaryNonsingularPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hi
  have hpsd := (boundary_projector_posSemidef U).submatrix (pairEmbedding i)
  have hpd := hpsd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdet)
  exact hpd.inv.trace_pos

theorem boundary_game_cleared_bound (U : BoundaryFrame) (hU : U.transpose*U=1) (i : Fin 6) :
    boundaryGameValue U hU *
      ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det ≤
      ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).trace := by
  let A := (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)
  have hA : A.PosSemidef := (boundary_projector_posSemidef U).submatrix _
  by_cases hdet : 0 < A.det
  · have hmem : i ∈ boundaryNonsingularPairs U := by
      simpa only [boundaryNonsingularPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hdet
    have hle := Finset.inf'_le (boundaryInverseTrace U) hmem
    change boundaryGameValue U hU ≤ Matrix.trace A⁻¹ at hle
    rw [boundary_any_two_inverse_trace] at hle
    have hh := (le_div_iff₀ hdet).mp hle
    simpa only [Matrix.trace,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] using hh
  · have hzero : A.det=0 := le_antisymm (le_of_not_gt hdet) hA.det_nonneg
    change boundaryGameValue U hU*A.det ≤ A.trace
    rw [hzero,mul_zero]
    exact hA.trace_nonneg

theorem two_regularized_inverse_trace_lower (A : Mat2) (hA : A.PosSemidef)
    (eps R : ℝ) (he : 0 < eps) (hR : 0 ≤ R) (hcleared : R*A.det ≤ A.trace) :
    R/(1+eps*R) ≤ Matrix.trace ((A+eps • (1 : Mat2))⁻¹) := by
  have hAs : A 1 0=A 0 1 := by
    have hh := congrArg (fun M : Mat2 => M 0 1) hA.isHermitian
    simpa [Matrix.conjTranspose] using hh
  have hpd : (A+eps • (1 : Mat2)).PosDef :=
    Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul he)
  have hd := hpd.det_pos
  have hden : 0 < 1+eps*R := by positivity
  have hdet : (A+eps • (1 : Mat2)).det = A.det+eps*A.trace+eps^2 := by
    norm_num [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
    ring
  have htr : (A+eps • (1 : Mat2)) 0 0+(A+eps • (1 : Mat2)) 1 1 = A.trace+2*eps := by
    norm_num [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
    ring
  rw [boundary_any_two_inverse_trace]
  apply (div_le_div_iff₀ hden hd).mpr
  rw [hdet,htr]
  have hpositive : 0 ≤ eps^2*R := mul_nonneg (sq_nonneg eps) hR
  nlinarith only [hcleared,hpositive,he]

theorem planeRegularizedGame_bounds (U : BoundaryFrame) (hU : U.transpose*U=1)
    (eps : ℝ) (he : 0 < eps) :
    boundaryGameValue U hU/(1+eps*boundaryGameValue U hU) ≤ planeRegularizedGame U eps ∧
      planeRegularizedGame U eps ≤ boundaryGameValue U hU := by
  have hB := boundary_game_pos U hU
  constructor
  · unfold planeRegularizedGame
    apply (Finset.le_inf'_iff Finset.univ_nonempty _).mpr
    intro i hi
    unfold inversePairPayoff
    rw [planeRegularized_block]
    exact two_regularized_inverse_trace_lower _
      ((boundary_projector_posSemidef U).submatrix _) eps (boundaryGameValue U hU)
      he hB.le (boundary_game_cleared_bound U hU i)
  · obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_inf'
      (boundary_nonsingular_pairs_nonempty U hU) (boundaryInverseTrace U)
    change boundaryGameValue U hU=boundaryInverseTrace U i at heq
    have hdet : 0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det := by
      simpa only [boundaryNonsingularPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    have hpsd := (boundary_projector_posSemidef U).submatrix (pairEmbedding i)
    have hpd := hpsd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdet)
    have hmono := two_by_two_inverse_trace_add_le _ (eps • (1 : Mat2)) hpd
      (Matrix.PosSemidef.one.smul he.le)
    have hmin : planeRegularizedGame U eps ≤ inversePairPayoff (planeRegularized U eps) i := by
      unfold planeRegularizedGame
      apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
      exact ⟨i,Finset.mem_univ _,le_rfl⟩
    unfold inversePairPayoff at hmin
    rw [planeRegularized_block] at hmin
    rw [heq]
    exact le_trans hmin hmono

theorem planeRegularizedGame_uniform_error (U : BoundaryFrame) (hU : U.transpose*U=1)
    (eps : ℝ) (he : 0 < eps) :
    0 ≤ boundaryGameValue U hU-planeRegularizedGame U eps ∧
      boundaryGameValue U hU-planeRegularizedGame U eps ≤ eps*gamma^2 := by
  obtain ⟨hlo,hhi⟩ := planeRegularizedGame_bounds U hU eps he
  have hB := boundary_game_pos U hU
  have hBg := boundary_game_value_le U hU
  have hgp := boundary_weight_constants.2.1
  have hden : 0 < 1+eps*boundaryGameValue U hU := by positivity
  have hclear := (div_le_iff₀ hden).mp hlo
  have hprod : 0 ≤ eps*boundaryGameValue U hU *
      (boundaryGameValue U hU-planeRegularizedGame U eps) :=
    mul_nonneg (mul_nonneg he.le hB.le) (sub_nonneg.mpr hhi)
  have hsquare : 0 ≤ eps*(gamma-boundaryGameValue U hU)*(gamma+boundaryGameValue U hU) :=
    mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hBg)) (by positivity)
  exact ⟨sub_nonneg.mpr hhi,by nlinarith only [hclear,hprod,hsquare]⟩

#print axioms boundary_game_pos
#print axioms planeRegularizedGame_bounds
#print axioms planeRegularizedGame_uniform_error

theorem planeRegularized_payoff_continuous (eps : ℝ) (he : 0 < eps) (i : Fin 6) :
    Continuous (fun U : BoundaryFrame => inversePairPayoff (planeRegularized U eps) i) := by
  have hM : Continuous (fun U : BoundaryFrame => planeRegularized U eps) := by
    unfold planeRegularized boundaryProjector
    fun_prop
  have hA := hM.matrix_submatrix (pairEmbedding i) (pairEmbedding i)
  apply continuous_iff_continuousAt.mpr
  intro U
  have hpd := (planeRegularized_posDef U eps he).submatrix (pairEmbedding_injective i)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit).ne_zero
  have hInvAt : ContinuousAt (fun A : Mat2 => A⁻¹)
      ((planeRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i)) :=
    continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  have hInv : ContinuousAt (fun W : BoundaryFrame =>
      ((planeRegularized W eps).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) U :=
    hInvAt.comp (f := fun W : BoundaryFrame =>
      (planeRegularized W eps).submatrix (pairEmbedding i) (pairEmbedding i)) hA.continuousAt
  have hTr : Continuous (fun A : Mat2 => Matrix.trace A) := continuous_id.matrix_trace
  exact hTr.continuousAt.comp (f := fun W : BoundaryFrame =>
    ((planeRegularized W eps).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) hInv

theorem planeRegularizedGame_continuous (eps : ℝ) (he : 0 < eps) :
    Continuous (fun U : BoundaryFrame => planeRegularizedGame U eps) := by
  unfold planeRegularizedGame
  apply Continuous.finset_inf'_apply Finset.univ_nonempty
  intro i hi
  exact planeRegularized_payoff_continuous eps he i

abbrev OrthonormalBoundaryFrame := {U : BoundaryFrame // U.transpose*U=1}

noncomputable def frameBoundaryGame (U : OrthonormalBoundaryFrame) : ℝ :=
  boundaryGameValue U.val U.property

theorem frameBoundaryGame_continuous : Continuous frameBoundaryGame := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨delta,hdelta,hsub⟩ := Metric.mem_uniformity_dist.mp hu
  have hgp : 0 < gamma := boundary_weight_constants.2.1
  let eps := delta/(2*gamma^2)
  have he : 0 < eps := by dsimp [eps]; positivity
  refine ⟨fun U : OrthonormalBoundaryFrame => planeRegularizedGame U.val eps,
    (planeRegularizedGame_continuous eps he).comp continuous_subtype_val,?_⟩
  intro U
  apply hsub
  rw [Real.dist_eq]
  obtain ⟨hlo,hhi⟩ := planeRegularizedGame_uniform_error U.val U.property eps he
  change |boundaryGameValue U.val U.property-planeRegularizedGame U.val eps| < delta
  rw [abs_of_nonneg hlo]
  have heq : eps*gamma^2=delta/2 := by dsimp [eps]; field_simp
  rw [heq] at hhi
  linarith

theorem orthonormalBoundaryFrame_entry_bounds (U : BoundaryFrame) (hU : U.transpose*U=1)
    (i : Fin 4) (j : Fin 2) : -1 ≤ U i j ∧ U i j ≤ 1 := by
  have hsum : ∑ k : Fin 4, U k j*U k j=1 := by
    have hh := congrArg (fun A : Mat2 => A j j) hU
    simpa [Matrix.mul_apply,Matrix.transpose_apply] using hh
  have hterm : U i j*U i j ≤ ∑ k : Fin 4, U k j*U k j :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (U k j)) (Finset.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (U i j-1),sq_nonneg (U i j+1)]

theorem orthonormalBoundaryFrame_isCompact :
    IsCompact {U : BoundaryFrame | U.transpose*U=1} := by
  have hclosed : IsClosed {U : BoundaryFrame | U.transpose*U=1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set BoundaryFrame) := isCompact_Icc.matrix
  apply hbox.of_isClosed_subset hclosed
  intro U hU i j
  exact orthonormalBoundaryFrame_entry_bounds U hU i j

noncomputable instance orthonormalBoundaryFrame_compactSpace : CompactSpace OrthonormalBoundaryFrame :=
  isCompact_iff_compactSpace.mp orthonormalBoundaryFrame_isCompact

#print axioms planeRegularizedGame_continuous
#print axioms frameBoundaryGame_continuous
#print axioms orthonormalBoundaryFrame_isCompact

def boundaryFrameMaximizers : Set OrthonormalBoundaryFrame :=
  {U | frameBoundaryGame U=gamma}

theorem boundaryFrameMaximizers_nonempty : boundaryFrameMaximizers.Nonempty := by
  refine ⟨⟨canonicalBoundaryFrame,canonical_boundary_frame_orthonormal⟩,?_⟩
  exact canonical_boundary_game_value

theorem boundaryFrameMaximizers_isClosed : IsClosed boundaryFrameMaximizers :=
  isClosed_eq frameBoundaryGame_continuous continuous_const

/-- Uniform separation from the actual boundary maximizer set. -/
theorem boundary_game_value_escape (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ U : OrthonormalBoundaryFrame,
      gamma-eta < frameBoundaryGame U → Metric.infDist U boundaryFrameMaximizers < delta := by
  let F : Set OrthonormalBoundaryFrame := {U | delta ≤ Metric.infDist U boundaryFrameMaximizers}
  have hclosed : IsClosed F := isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hcompact : IsCompact F := hclosed.isCompact
  by_cases hne : F.Nonempty
  · obtain ⟨V,hV,hmax⟩ := hcompact.exists_isMaxOn hne frameBoundaryGame_continuous.continuousOn
    have hle : frameBoundaryGame V ≤ gamma := boundary_game_value_le V.val V.property
    have hlt : frameBoundaryGame V < gamma := by
      by_contra hnot
      have heq : frameBoundaryGame V=gamma := le_antisymm hle (le_of_not_gt hnot)
      have hmem : V ∈ boundaryFrameMaximizers := heq
      have hzero := Metric.infDist_zero_of_mem hmem
      change delta ≤ Metric.infDist V boundaryFrameMaximizers at hV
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

/-- Value convergence is equivalent to approaching the actual maximizer set
in the compact real orthonormal frame domain. This does not identify that
set with a particular signed coordinate orbit. -/
theorem boundary_game_maximizer_stability (U : ℕ → OrthonormalBoundaryFrame) :
    Filter.Tendsto (fun n => frameBoundaryGame (U n)) Filter.atTop (nhds gamma) ↔
    Filter.Tendsto (fun n => Metric.infDist (U n) boundaryFrameMaximizers) Filter.atTop (nhds 0) := by
  constructor
  · intro hlim
    apply Metric.tendsto_nhds.mpr
    intro delta hdelta
    obtain ⟨eta,heta,hescape⟩ := boundary_game_value_escape delta hdelta
    have hh := hlim.eventually (eventually_gt_nhds (by linarith : gamma-eta < gamma))
    filter_upwards [hh] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.infDist_nonneg]
    exact hescape (U n) hn
  · intro hlim
    apply Metric.tendsto_nhds.mpr
    intro delta hdelta
    have huc := CompactSpace.uniformContinuous_of_continuous frameBoundaryGame_continuous
    obtain ⟨eta,heta,hclose⟩ := Metric.uniformContinuous_iff.mp huc delta hdelta
    have hh := hlim.eventually (eventually_lt_nhds heta)
    filter_upwards [hh] with n hn
    obtain ⟨V,hV,hdist⟩ := (Metric.infDist_lt_iff boundaryFrameMaximizers_nonempty).mp hn
    have hvalue := hclose hdist
    change frameBoundaryGame V=gamma at hV
    rwa [hV] at hvalue

#print axioms boundary_game_value_escape
#print axioms boundary_game_maximizer_stability

end PriceOfChoosingTwo
