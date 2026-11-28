import PriceOfChoosingTwo.MatrixBridge

/-! Classical size-two volume-sampling normalization and expectation for the
actual real four-by-four residual definitions. This is a formal verification
of an inherited classical identity, not a novelty claim. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem sampling_matrix_coordinates (K : Mat4) :
    K = !![K 0 0, K 0 1, K 0 2, K 0 3;
            K 1 0, K 1 1, K 1 2, K 1 3;
            K 2 0, K 2 1, K 2 2, K 2 3;
            K 3 0, K 3 1, K 3 2, K 3 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sampling_spectrum_coordinates (lam : Fin 4 → ℝ) :
    lam = ![lam 0, lam 1, lam 2, lam 3] := by
  ext i
  fin_cases i <;> rfl

noncomputable def samplingWeightedPolynomial (K : Mat4) (i : Fin 6) : ℝ :=
  (K.submatrix (pairEmbedding i) (pairEmbedding i)).det * Matrix.trace K -
    Matrix.trace (K.submatrix id (pairEmbedding i) *
      (K.submatrix (pairEmbedding i) (pairEmbedding i)).adjugate *
      K.submatrix (pairEmbedding i) id)

theorem sampling_weighted_residual (K : Mat4) (i : Fin 6)
    (hdet : (K.submatrix (pairEmbedding i) (pairEmbedding i)).det ≠ 0) :
    (K.submatrix (pairEmbedding i) (pairEmbedding i)).det * residual K i =
      samplingWeightedPolynomial K i := by
  unfold residual samplingWeightedPolynomial
  rw [Matrix.trace_sub, Matrix.inv_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv,
    smul_eq_mul]
  field_simp

theorem sampling_sum_principal_two (K : Mat4) :
    2 * (∑ i : Fin 6, (K.submatrix (pairEmbedding i) (pairEmbedding i)).det) =
      Matrix.trace K ^ 2 - Matrix.trace (K * K) := by
  rw [sampling_matrix_coordinates K]
  norm_num [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Matrix.submatrix,
    pairEmbedding, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ]
  ring

theorem sampling_sum_weighted_polynomial (K : Mat4) :
    2 * (∑ i : Fin 6, samplingWeightedPolynomial K i) =
      Matrix.trace K ^ 3 - 3 * Matrix.trace K * Matrix.trace (K * K) +
        2 * Matrix.trace (K * K * K) := by
  rw [sampling_matrix_coordinates K]
  norm_num [samplingWeightedPolynomial, Matrix.det_fin_two, Matrix.adjugate_fin_two,
    Matrix.trace, Matrix.mul_apply, Matrix.submatrix, pairEmbedding, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ]
  ring

theorem sampling_orthogonal_orbit_mul (lam mu : Fin 4 → ℝ) (V : Mat4)
    (hV : realOrthogonal V) :
    orbitKernel lam V * orbitKernel mu V = orbitKernel (fun i => lam i * mu i) V := by
  have hVV : V * V.transpose = 1 := mul_eq_one_comm.mp hV
  calc
    orbitKernel lam V * orbitKernel mu V =
        V.transpose * (Matrix.diagonal lam * (V * V.transpose) * Matrix.diagonal mu) * V := by
      simp only [orbitKernel, Matrix.mul_assoc]
    _ = orbitKernel (fun i => lam i * mu i) V := by
      rw [hVV]
      simp only [Matrix.mul_one, Matrix.diagonal_mul_diagonal, orbitKernel]

theorem sampling_orbit_trace_powers (lam : Fin 4 → ℝ) (V : Mat4) (hV : realOrthogonal V) :
    Matrix.trace (orbitKernel lam V) = ∑ i, lam i ∧
    Matrix.trace (orbitKernel lam V * orbitKernel lam V) = ∑ i, lam i ^ 2 ∧
    Matrix.trace (orbitKernel lam V * orbitKernel lam V * orbitKernel lam V) =
      ∑ i, lam i ^ 3 := by
  constructor
  · rw [orthogonal_orbit_trace lam V hV, Matrix.trace_diagonal]
  constructor
  · rw [sampling_orthogonal_orbit_mul lam lam V hV,
      orthogonal_orbit_trace _ V hV, Matrix.trace_diagonal]
    congr 1
    ext i
    ring
  · rw [sampling_orthogonal_orbit_mul lam lam V hV,
      sampling_orthogonal_orbit_mul _ lam V hV,
      orthogonal_orbit_trace _ V hV, Matrix.trace_diagonal]
    congr 1
    ext i
    ring

theorem sampling_spectral_principal_two (lam : Fin 4 → ℝ) (V : Mat4)
    (hV : realOrthogonal V) :
    (∑ i : Fin 6, ((orbitKernel lam V).submatrix
      (pairEmbedding i) (pairEmbedding i)).det) = spectrumE2 lam := by
  have hh := sampling_sum_principal_two (orbitKernel lam V)
  obtain ⟨h1, h2, _⟩ := sampling_orbit_trace_powers lam V hV
  rw [h1, h2] at hh
  have he : (∑ i, lam i) ^ 2 - (∑ i, lam i ^ 2) = 2 * spectrumE2 lam := by
    rw [sampling_spectrum_coordinates lam]
    norm_num [Fin.sum_univ_succ, Fin.succ, spectrumE2, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  rw [he] at hh
  linarith only [hh]

theorem sampling_spectral_weighted_sum (lam : Fin 4 → ℝ) (V : Mat4)
    (hV : realOrthogonal V) :
    (∑ i : Fin 6, samplingWeightedPolynomial (orbitKernel lam V) i) =
      3 * spectrumE3 lam := by
  have hh := sampling_sum_weighted_polynomial (orbitKernel lam V)
  obtain ⟨h1, h2, h3⟩ := sampling_orbit_trace_powers lam V hV
  rw [h1, h2, h3] at hh
  have he : (∑ i, lam i) ^ 3 - 3 * (∑ i, lam i) * (∑ i, lam i ^ 2) +
      2 * (∑ i, lam i ^ 3) = 6 * spectrumE3 lam := by
    rw [sampling_spectrum_coordinates lam]
    norm_num [Fin.sum_univ_succ, Fin.succ, spectrumE3, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  rw [he] at hh
  linarith only [hh]

theorem sampling_spectrum_e2_pos (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) :
    0 < spectrumE2 lam := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  unfold spectrumE2
  positivity

theorem volume_probabilities_normalized (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Mat4) (hV : realOrthogonal V) :
    (∑ i : Fin 6, volumeProbability (orbitKernel lam V) lam i) = 1 := by
  unfold volumeProbability
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, sampling_spectral_principal_two lam V hV]
  rw [← div_eq_mul_inv]
  exact div_self (ne_of_gt (sampling_spectrum_e2_pos lam hpos))

/-- Original volumeMean, with its principal-minor probabilities and Schur
residual definition, equals the classical spectrum-only expectation. -/
theorem volume_mean_classical (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Mat4) (hV : realOrthogonal V) :
    volumeMean (orbitKernel lam V) lam = classicalY lam := by
  have hK := orthogonal_orbit_posDef lam hpos V hV
  have hdet (i : Fin 6) :
      ((orbitKernel lam V).submatrix (pairEmbedding i) (pairEmbedding i)).det ≠ 0 := by
    have hA := hK.submatrix (pairEmbedding_injective i)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit).ne_zero
  unfold volumeMean volumeProbability classicalY
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simp only [← div_eq_mul_inv]
  have hsum :
      (∑ i : Fin 6, ((orbitKernel lam V).submatrix
        (pairEmbedding i) (pairEmbedding i)).det * residual (orbitKernel lam V) i) =
      ∑ i : Fin 6, samplingWeightedPolynomial (orbitKernel lam V) i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact sampling_weighted_residual _ i (hdet i)
  rw [hsum, sampling_spectral_weighted_sum lam V hV]

theorem sampling_orbit_entry (lam : Fin 4 → ℝ) (V : Mat4) (i j : Fin 4) :
    orbitKernel lam V i j = ∑ r : Fin 4, lam r * V r i * V r j := by
  unfold orbitKernel
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply]
  ring

theorem sampling_principal_two_nonneg (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Mat4) (i : Fin 6) :
    0 ≤ ((orbitKernel lam V).submatrix (pairEmbedding i) (pairEmbedding i)).det := by
  let x : Fin 4 → ℝ := fun r => V r (pairEmbedding i 0)
  let y : Fin 4 → ℝ := fun r => V r (pairEmbedding i 1)
  have he : ((orbitKernel lam V).submatrix (pairEmbedding i) (pairEmbedding i)).det =
      lam 0 * lam 1 * (x 0 * y 1 - x 1 * y 0) ^ 2 +
      lam 0 * lam 2 * (x 0 * y 2 - x 2 * y 0) ^ 2 +
      lam 0 * lam 3 * (x 0 * y 3 - x 3 * y 0) ^ 2 +
      lam 1 * lam 2 * (x 1 * y 2 - x 2 * y 1) ^ 2 +
      lam 1 * lam 3 * (x 1 * y 3 - x 3 * y 1) ^ 2 +
      lam 2 * lam 3 * (x 2 * y 3 - x 3 * y 2) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, sampling_orbit_entry]
    change (∑ r, lam r * x r * x r) * (∑ r, lam r * y r * y r) -
      (∑ r, lam r * x r * y r) * (∑ r, lam r * y r * x r) = _
    rw [sampling_spectrum_coordinates lam, sampling_spectrum_coordinates x,
      sampling_spectrum_coordinates y]
    norm_num [Fin.sum_univ_succ, Fin.succ, Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  rw [he]
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  positivity

theorem volume_probabilities_positive (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Mat4) (hV : realOrthogonal V) (i : Fin 6) :
    0 < volumeProbability (orbitKernel lam V) lam i := by
  have hK := orthogonal_orbit_posDef lam hpos V hV
  have hA := hK.submatrix (pairEmbedding_injective i)
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit).ne_zero
  have hnonneg := sampling_principal_two_nonneg lam hpos V i
  unfold volumeProbability
  exact div_pos (lt_of_le_of_ne hnonneg (Ne.symm hn)) (sampling_spectrum_e2_pos lam hpos)

theorem original_volume_sampling_identity (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (V : Mat4) (hV : realOrthogonal V) :
    (∀ i : Fin 6, 0 < volumeProbability (orbitKernel lam V) lam i) ∧
    (∑ i : Fin 6, volumeProbability (orbitKernel lam V) lam i) = 1 ∧
    volumeMean (orbitKernel lam V) lam = classicalY lam := by
  exact ⟨volume_probabilities_positive lam hpos V hV,
    volume_probabilities_normalized lam hpos V hV, volume_mean_classical lam hpos V hV⟩

#print axioms original_volume_sampling_identity
#print axioms volume_probabilities_positive
#print axioms volume_probabilities_normalized
#print axioms volume_mean_classical
#print axioms sampling_spectral_principal_two
#print axioms sampling_spectral_weighted_sum
#print axioms sampling_weighted_residual
#print axioms sampling_sum_principal_two
#print axioms sampling_sum_weighted_polynomial

end PriceOfChoosingTwo
