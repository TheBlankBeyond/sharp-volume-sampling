import PriceOfChoosingTwo
/-! Reviewer-written restatements (Claude independent review, 2026-11-28).
Claims A and B are phrased with Mathlib primitives; Claim E uses the project objective definitions,
then proved from the authors' theorems. If the authors' definitions did not mean what the
manuscript says, these would fail to elaborate or be unprovable by unfolding. -/
open Matrix

namespace ReviewerCheck

/-- the six coordinate pairs, listed independently -/
def pairs : Fin 6 → Fin 2 → Fin 4
  | 0 => ![0,1] | 1 => ![0,2] | 2 => ![0,3] | 3 => ![1,2] | 4 => ![1,3] | _ => ![2,3]

/-- Claim B in the frozen "∀λ ∃V ∀I" form, stated with Mathlib primitives. -/
theorem claimB_forall_exists_forall (lam : Fin 4 → ℝ)
    (hpos : ∀ i, 0 < lam i) (h01 : lam 1 ≤ lam 0) (h12 : lam 2 ≤ lam 1) (h23 : lam 3 ≤ lam 2) :
    ∃ V : Matrix (Fin 4) (Fin 4) ℝ, Vᵀ * V = 1 ∧ ∀ i : Fin 6,
      (3 + Real.sqrt 5) / 6 *
        (3 * (lam 0*lam 1*lam 2 + lam 0*lam 1*lam 3 + lam 0*lam 2*lam 3 + lam 1*lam 2*lam 3) /
          (lam 0*lam 1 + lam 0*lam 2 + lam 0*lam 3 + lam 1*lam 2 + lam 1*lam 3 + lam 2*lam 3))
      < trace (Vᵀ * diagonal lam * V -
          (Vᵀ * diagonal lam * V).submatrix id (pairs i) *
          ((Vᵀ * diagonal lam * V).submatrix (pairs i) (pairs i))⁻¹ *
          (Vᵀ * diagonal lam * V).submatrix (pairs i) id) := by
  have hspec : PriceOfChoosingTwo.positiveOrderedSpectrum lam := ⟨hpos, h01, h12, h23⟩
  obtain ⟨V, hV, hatt⟩ := PriceOfChoosingTwo.worstOrientationBest_attained lam hpos
  have hlt := PriceOfChoosingTwo.sharpMatrixComparison lam hspec
  refine ⟨V, hV, fun i => ?_⟩
  have hle : PriceOfChoosingTwo.bestPair (PriceOfChoosingTwo.orbitKernel lam V) ≤
      PriceOfChoosingTwo.residual (PriceOfChoosingTwo.orbitKernel lam V) i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hpairs : pairs i = PriceOfChoosingTwo.pairEmbedding i := by
    fin_cases i <;> rfl
  have := lt_of_lt_of_le (hatt ▸ hlt) hle
  simpa [PriceOfChoosingTwo.residual, PriceOfChoosingTwo.orbitKernel, hpairs,
    PriceOfChoosingTwo.classicalY, PriceOfChoosingTwo.spectrumE2, PriceOfChoosingTwo.spectrumE3,
    PriceOfChoosingTwo.cStar] using this

/-- Claim A (expectation identity) with Mathlib primitives. -/
theorem claimA_expectation (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Matrix (Fin 4) (Fin 4) ℝ) (hV : Vᵀ * V = 1) :
    (∑ i : Fin 6,
      ((Vᵀ * diagonal lam * V).submatrix (pairs i) (pairs i)).det /
        (lam 0*lam 1 + lam 0*lam 2 + lam 0*lam 3 + lam 1*lam 2 + lam 1*lam 3 + lam 2*lam 3) *
      trace (Vᵀ * diagonal lam * V -
          (Vᵀ * diagonal lam * V).submatrix id (pairs i) *
          ((Vᵀ * diagonal lam * V).submatrix (pairs i) (pairs i))⁻¹ *
          (Vᵀ * diagonal lam * V).submatrix (pairs i) id))
    = 3 * (lam 0*lam 1*lam 2 + lam 0*lam 1*lam 3 + lam 0*lam 2*lam 3 + lam 1*lam 2*lam 3) /
          (lam 0*lam 1 + lam 0*lam 2 + lam 0*lam 3 + lam 1*lam 2 + lam 1*lam 3 + lam 2*lam 3) := by
  have h := PriceOfChoosingTwo.volume_mean_classical lam hpos V hV
  have hpairs : ∀ i, pairs i = PriceOfChoosingTwo.pairEmbedding i := by
    intro i; fin_cases i <;> rfl
  simpa [PriceOfChoosingTwo.volumeMean, PriceOfChoosingTwo.volumeProbability,
    PriceOfChoosingTwo.residual, PriceOfChoosingTwo.orbitKernel, hpairs,
    PriceOfChoosingTwo.classicalY, PriceOfChoosingTwo.spectrumE2,
    PriceOfChoosingTwo.spectrumE3] using h

/-- Claim E necessity restated: the conclusion is about λ₃/λ₂ and λ₄/λ₃ (0-based indices 2/1, 3/2). -/
theorem claimE_iff (lam : ℕ → Fin 4 → ℝ) (hlam : ∀ n, PriceOfChoosingTwo.positiveOrderedSpectrum (lam n)) :
    Filter.Tendsto (fun n => PriceOfChoosingTwo.worstOrientationBest (lam n) /
        PriceOfChoosingTwo.classicalY (lam n)) Filter.atTop (nhds ((3 + Real.sqrt 5) / 6)) ↔
    (Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :=
  PriceOfChoosingTwo.spectral_sharpness_iff lam hlam

end ReviewerCheck

#print axioms ReviewerCheck.claimB_forall_exists_forall
#print axioms ReviewerCheck.claimA_expectation
#print axioms ReviewerCheck.claimE_iff
-- metric used in Claim F distance: show the instance argument explicitly
set_option pp.explicit true in
#print PriceOfChoosingTwo.canonicalSignedOrbitDistance

