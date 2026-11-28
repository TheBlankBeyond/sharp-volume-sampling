import PriceOfChoosingTwo.SpectralSufficiency

/-! Positive homogeneity of the original matrix ratio. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000

theorem orbitKernel_mul (lam : Fin 4 → ℝ) (V : Mat4) (t : ℝ) :
    orbitKernel (fun i => t*lam i) V = t • orbitKernel lam V := by
  ext i j
  rw [orbitKernel_entry, Matrix.smul_apply, orbitKernel_entry]
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem residual_mul (K : Mat4) (hK : K.PosDef) (t : ℝ) (ht : 0 < t) (i : Fin 6) :
    residual (t • K) i = t*residual K i := by
  letI : Invertible t := invertibleOfNonzero (ne_of_gt ht)
  have hinv : (t • K)⁻¹ = t⁻¹ • K⁻¹ := by
    simpa only [invOf_eq_inv] using
      Matrix.inv_smul K t ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit)
  rw [residual_inverse_complement _ (hK.smul ht), residual_inverse_complement _ hK, hinv]
  unfold inversePairPayoff
  change Matrix.trace ((t⁻¹ • K⁻¹.submatrix (pairEmbedding i.rev) (pairEmbedding i.rev))⁻¹) = _
  rw [two_inverse_trace_smul _ _ (inv_ne_zero (ne_of_gt ht)), inv_inv]

theorem bestPair_mul (K : Mat4) (hK : K.PosDef) (t : ℝ) (ht : 0 < t) :
    bestPair (t • K) = t*bestPair K := by
  have hmin (M : Mat4) (i : Fin 6) : bestPair M ≤ residual M i := by
    unfold bestPair
    apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
    exact ⟨i,Finset.mem_univ _,le_rfl⟩
  apply le_antisymm
  · obtain ⟨i,hi,heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (residual K)
    change bestPair K = residual K i at heq
    calc
      bestPair (t • K) ≤ residual (t • K) i := hmin _ i
      _ = t*residual K i := residual_mul K hK t ht i
      _ = t*bestPair K := by rw [heq]
  · unfold bestPair
    apply (Finset.le_inf'_iff Finset.univ_nonempty (residual (t • K))).mpr
    intro i hi
    rw [residual_mul K hK t ht i]
    exact mul_le_mul_of_nonneg_left (hmin K i) ht.le

theorem classicalY_mul (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (t : ℝ) (ht : 0 < t) : classicalY (fun i => t*lam i) = t*classicalY lam := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have hE : 0 < spectrumE2 lam := by unfold spectrumE2; positivity
  have he2 : spectrumE2 (fun i => t*lam i) = t^2*spectrumE2 lam := by
    unfold spectrumE2
    ring
  have he3 : spectrumE3 (fun i => t*lam i) = t^3*spectrumE3 lam := by
    unfold spectrumE3
    ring
  unfold classicalY
  rw [he2,he3]
  field_simp

theorem worstOrientationBest_mul (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (t : ℝ) (ht : 0 < t) :
    worstOrientationBest (fun i => t*lam i) = t*worstOrientationBest lam := by
  have hscaled : ∀ i, 0 < t*lam i := fun i => mul_pos ht (hpos i)
  have hpoint (V : Mat4) (hV : realOrthogonal V) :
      bestPair (orbitKernel (fun i => t*lam i) V) = t*bestPair (orbitKernel lam V) := by
    rw [orbitKernel_mul, bestPair_mul _ (orthogonal_orbit_posDef lam hpos V hV) t ht]
  have hmem (mu : Fin 4 → ℝ) (V : Mat4) (hV : realOrthogonal V) :
      bestPair (orbitKernel mu V) ∈ {v : ℝ | ∃ W : Mat4, realOrthogonal W ∧ v=bestPair (orbitKernel mu W)} :=
    ⟨V,hV,rfl⟩
  have hne (mu : Fin 4 → ℝ) :
      Set.Nonempty {v : ℝ | ∃ W : Mat4, realOrthogonal W ∧ v=bestPair (orbitKernel mu W)} := by
    exact ⟨bestPair (orbitKernel mu 1),1,by simp [realOrthogonal],rfl⟩
  apply le_antisymm
  · unfold worstOrientationBest
    apply csSup_le (hne _)
    rintro v ⟨V,hV,rfl⟩
    rw [hpoint V hV]
    exact mul_le_mul_of_nonneg_left (le_csSup (orbit_best_bddAbove lam hpos) (hmem lam V hV)) ht.le
  · have hrev : worstOrientationBest lam ≤ worstOrientationBest (fun i => t*lam i)/t := by
      unfold worstOrientationBest
      apply csSup_le (hne _)
      rintro v ⟨V,hV,rfl⟩
      apply (le_div_iff₀ ht).mpr
      have hh := le_csSup (orbit_best_bddAbove (fun i => t*lam i) hscaled)
        (hmem (fun i => t*lam i) V hV)
      rw [hpoint V hV] at hh
      simpa only [mul_comm] using hh
    have hh := mul_le_mul_of_nonneg_left hrev ht.le
    have hcancel : t*(worstOrientationBest (fun i => t*lam i)/t) =
        worstOrientationBest (fun i => t*lam i) := by field_simp
    rwa [hcancel] at hh

theorem normalizedWorst_mul (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (t : ℝ) (ht : 0 < t) :
    normalizedWorst (fun i => t*lam i) = normalizedWorst lam := by
  unfold normalizedWorst
  rw [worstOrientationBest_mul lam hpos t ht, classicalY_mul lam hpos t ht]
  field_simp

theorem positiveOrderedSpectrum_mul (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam)
    (t : ℝ) (ht : 0 < t) : positiveOrderedSpectrum (fun i => t*lam i) := by
  obtain ⟨hpos,h10,h21,h32⟩ := hlam
  exact ⟨fun i => mul_pos ht (hpos i),mul_le_mul_of_nonneg_left h10 ht.le,
    mul_le_mul_of_nonneg_left h21 ht.le,mul_le_mul_of_nonneg_left h32 ht.le⟩

#print axioms residual_mul
#print axioms bestPair_mul
#print axioms worstOrientationBest_mul
#print axioms normalizedWorst_mul

end PriceOfChoosingTwo
