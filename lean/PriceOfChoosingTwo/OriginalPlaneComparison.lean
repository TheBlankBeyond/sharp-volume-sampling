import PriceOfChoosingTwo.PlaneStability

/-! Uniform comparison of the actual Schur-residual minimum with its real
tail-plane boundary game. Frozen modules are unchanged. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem inverse_orbit_plane_upper (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (V : Mat4) (hV : realOrthogonal V) :
    bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) ≤
      boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV) / c := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  let K := orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  have hK : K.PosDef := orthogonal_orbit_posDef _ hpos V hV
  have hinv := orthogonal_orbit_inverse _ (fun i => ne_of_gt (hpos i)) V hV
  have hv : (fun i => ((![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i)⁻¹) = ![a,b,c,d] := by
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three]
  rw [hv] at hinv
  obtain ⟨E,hE,hdecomp⟩ := inverse_orbit_tail_decomposition a b c d ha.le hb.le hcd V
  obtain ⟨j,hj,heq⟩ := Finset.exists_mem_eq_inf'
    (boundary_nonsingular_pairs_nonempty (tailFrame V) (tailFrame_orthonormal V hV))
    (boundaryInverseTrace (tailFrame V))
  change boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV) =
    boundaryInverseTrace (tailFrame V) j at heq
  have hdet : 0 < ((boundaryProjector (tailFrame V)).submatrix (pairEmbedding j) (pairEmbedding j)).det := by
    simpa only [boundaryNonsingularPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hj
  let Q := (boundaryProjector (tailFrame V)).submatrix (pairEmbedding j) (pairEmbedding j)
  let F := E.submatrix (pairEmbedding j) (pairEmbedding j)
  have hQpsd : Q.PosSemidef := (boundary_projector_posSemidef (tailFrame V)).submatrix _
  have hQ : Q.PosDef := hQpsd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdet)
  have hF : F.PosSemidef := hE.submatrix _
  have hmono := two_by_two_inverse_trace_add_le (c • Q) F (hQ.smul hc) hF
  have hL : K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j) = c • Q + F := by
    rw [hinv,hdecomp]
    rfl
  have hpay : inversePairPayoff K⁻¹ j ≤
      boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV) / c := by
    unfold inversePairPayoff
    rw [hL]
    calc
      Matrix.trace ((c • Q+F)⁻¹) ≤ Matrix.trace ((c • Q)⁻¹) := hmono
      _ = c⁻¹ * Matrix.trace Q⁻¹ := two_inverse_trace_smul Q c (ne_of_gt hc)
      _ = _ := by rw [heq]; simp [boundaryInverseTrace,Q,div_eq_mul_inv,mul_comm]
  have hmin : bestPair K ≤ residual K j.rev := by
    unfold bestPair
    apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
    exact ⟨j.rev, Finset.mem_univ _, le_rfl⟩
  rw [residual_inverse_complement K hK j.rev, Fin.rev_rev] at hmin
  exact le_trans hmin hpay

theorem inverse_orbit_dominating_plane (a b c d : ℝ)
    (ha : a ≤ b) (hb : 0 ≤ b) (hc : c ≤ d) (V : Mat4) (hV : realOrthogonal V) :
    ∃ E : Mat4, E.PosSemidef ∧
      d • boundaryProjector (tailFrame V) + b • (1 : Mat4) = orbitKernel ![a,b,c,d] V + E := by
  let E := orbitKernel ![b-a,0,d+b-c,b] V
  have hdiag : (Matrix.diagonal (![b-a,0,d+b-c,b] : Fin 4 → ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith
  have hE : E.PosSemidef := by
    have hh := hdiag.conjTranspose_mul_mul_same V
    simpa [E,orbitKernel,Matrix.conjTranspose] using hh
  have hconst : orbitKernel (fun _ : Fin 4 => b) V = b • (1 : Mat4) := by
    have hdiag : Matrix.diagonal (fun _ : Fin 4 => b) = b • (1 : Mat4) := by
      ext i j
      simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    unfold orbitKernel
    rw [hdiag]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    rw [hV]
  refine ⟨E,hE,?_⟩
  rw [← hconst]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [orbitKernel_entry,orbitKernel_entry]
  change d * boundaryProjector (tailFrame V) i j + _ = _ + orbitKernel ![b-a,0,d+b-c,b] V i j
  rw [orbitKernel_entry]
  norm_num [boundaryProjector,tailFrame,Matrix.mul_apply,Matrix.submatrix,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,smul_eq_mul]
  simp only [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
  ring

theorem plane_scaled_regularized_lower (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) (i : Fin 6) :
    boundaryGameValue U hU / (d + b * boundaryGameValue U hU) ≤
      inversePairPayoff (d • boundaryProjector U + b • (1 : Mat4)) i := by
  let R := boundaryGameValue U hU
  have hR : 0 < R := boundary_game_pos U hU
  have heps : 0 < b / d := div_pos hb hd
  let A := (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)
  have hA : A.PosSemidef := (boundary_projector_posSemidef U).submatrix _
  have hlo := two_regularized_inverse_trace_lower A hA (b / d) R heps hR.le
    (boundary_game_cleared_bound U hU i)
  have hblock : (d • boundaryProjector U + b • (1 : Mat4)).submatrix
      (pairEmbedding i) (pairEmbedding i) = d • (A + (b / d) • (1 : Mat2)) := by
    change d • A + b • ((1 : Mat4).submatrix (pairEmbedding i) (pairEmbedding i)) = _
    rw [boundary_pair_identity,smul_add,smul_smul]
    congr 1
    field_simp
  unfold inversePairPayoff
  rw [hblock,two_inverse_trace_smul _ d (ne_of_gt hd)]
  have hh := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hd.le)
  have hden : 0 < 1 + (b / d) * R := by positivity
  have hden2 : 0 < d + b * R := by positivity
  have hid : d⁻¹ * (R / (1 + (b / d) * R)) = R / (d + b * R) := by
    field_simp
  rw [hid] at hh
  exact hh

theorem inverse_orbit_plane_lower (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (V : Mat4) (hV : realOrthogonal V) :
    boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV) /
      (d + b * boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV)) ≤
      bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  let K := orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  have hK : K.PosDef := orthogonal_orbit_posDef _ hpos V hV
  have hinv := orthogonal_orbit_inverse _ (fun i => ne_of_gt (hpos i)) V hV
  have hv : (fun i => ((![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i)⁻¹) = ![a,b,c,d] := by
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three]
  rw [hv] at hinv
  obtain ⟨E,hE,hdom⟩ := inverse_orbit_dominating_plane a b c d hab hb.le hcd V hV
  unfold bestPair
  apply (Finset.le_inf'_iff Finset.univ_nonempty _).mpr
  intro i hi
  rw [residual_inverse_complement K hK i]
  have hlo := plane_scaled_regularized_lower (tailFrame V) (tailFrame_orthonormal V hV) b d hb hd i.rev
  rw [hdom] at hlo
  have hmono := two_by_two_inverse_trace_add_le
    ((orbitKernel ![a,b,c,d] V).submatrix (pairEmbedding i.rev) (pairEmbedding i.rev))
    (E.submatrix (pairEmbedding i.rev) (pairEmbedding i.rev))
    ((orthogonal_orbit_posDef ![a,b,c,d] (by
      intro j
      fin_cases j <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> assumption) V hV).submatrix
        (pairEmbedding_injective i.rev)) (hE.submatrix _)
  rw [hinv]
  exact le_trans hlo hmono

theorem inverse_orbit_plane_error (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (V : Mat4) (hV : realOrthogonal V) :
    let R := boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV);
    -(b / d) * gamma ^ 2 ≤ d * bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) - R ∧
    d * bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) - R ≤ (d / c - 1) * gamma := by
  dsimp only
  let R := boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV)
  let F := bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V)
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hR : 0 < R := boundary_game_pos _ _
  have hRg : R ≤ gamma := boundary_game_value_le _ _
  have hg : 0 < gamma := boundary_weight_constants.2.1
  have hlo : R / (d + b * R) ≤ F := inverse_orbit_plane_lower a b c d ha hab hbc hcd V hV
  have hhi : F ≤ R / c := inverse_orbit_plane_upper a b c d ha hab hbc hcd V hV
  have hden : 0 < d + b * R := by positivity
  constructor
  · have hclear := (div_le_iff₀ hden).mp hlo
    have hsq := mul_nonneg (sub_nonneg.mpr hRg) (show 0 ≤ gamma + R by positivity)
    have hbd : 0 ≤ (b / d) * gamma ^ 2 := by positivity
    by_cases hgap : 0 ≤ R - d * F
    · have h1 := mul_le_mul_of_nonneg_left hclear hd.le
      have h2 := mul_nonneg (mul_nonneg hb.le hR.le) hgap
      have h3 := mul_nonneg hb.le hsq
      have hbound : d * (R - d * F) ≤ b * gamma ^ 2 := by nlinarith only [h1, h2, h3]
      have hid : b * gamma ^ 2 = d * ((b / d) * gamma ^ 2) := by field_simp
      rw [hid] at hbound
      have hh := (mul_le_mul_iff_right₀ hd).mp hbound
      change -(b / d) * gamma ^ 2 ≤ d * F - R
      linarith only [hh]
    · change -(b / d) * gamma ^ 2 ≤ d * F - R
      linarith only [hgap, hbd]
  · have h1 := mul_le_mul_of_nonneg_left hhi hd.le
    have hscale : d * (R / c) = (d / c) * R := by ring
    rw [hscale] at h1
    have hratio : 0 ≤ d / c - 1 := by
      have hh : (1 : ℝ) ≤ d / c := (le_div_iff₀ hc).mpr (by simpa only [one_mul] using hcd)
      linarith only [hh]
    have h2 := mul_nonneg hratio (sub_nonneg.mpr hRg)
    change d * F - R ≤ _
    nlinarith only [h1, h2]

theorem original_plane_error_bounds (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam)
    (V : Mat4) (hV : realOrthogonal V) :
    let R := boundaryGameValue (tailFrame V) (tailFrame_orthonormal V hV);
    -(lam 3 / lam 1) * gamma ^ 2 ≤ (lam 3)⁻¹ * bestPair (orbitKernel lam V) - R ∧
    (lam 3)⁻¹ * bestPair (orbitKernel lam V) - R ≤ (lam 2 / lam 3 - 1) * gamma := by
  obtain ⟨hpos,h10,h21,h32⟩ := hlam
  let a := (lam 0)⁻¹
  let b := (lam 1)⁻¹
  let c := (lam 2)⁻¹
  let d := (lam 3)⁻¹
  have ha : 0 < a := inv_pos.mpr (hpos 0)
  have hab : a ≤ b := by simpa [a,b,one_div] using one_div_le_one_div_of_le (hpos 1) h10
  have hbc : b ≤ c := by simpa [b,c,one_div] using one_div_le_one_div_of_le (hpos 2) h21
  have hcd : c ≤ d := by simpa [c,d,one_div] using one_div_le_one_div_of_le (hpos 3) h32
  have hvec : (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) = lam := by
    ext i
    fin_cases i <;> simp [a,b,c,d,Matrix.cons_val_two,Matrix.cons_val_three]
  have hh := inverse_orbit_plane_error a b c d ha hab hbc hcd V hV
  dsimp only at hh ⊢
  rw [hvec] at hh
  have hbd : b / d = lam 3 / lam 1 := by dsimp [b,d]; field_simp
  have hdc : d / c = lam 2 / lam 3 := by dsimp [c,d]; field_simp
  simpa only [hbd,hdc,d] using hh

theorem spectral_inverse_ratio_limits (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (hgap : Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => lam n 3 / lam n 1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => lam n 3 / lam n 0) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => lam n 2 / lam n 3) Filter.atTop (nhds 1) := by
  have hr2 : Filter.Tendsto (fun n => lam n 3 / lam n 1) Filter.atTop (nhds 0) := by
    have hh := hgap.mul htail
    have heq : (fun n => (lam n 2 / lam n 1) * (lam n 3 / lam n 2)) =
        (fun n => lam n 3 / lam n 1) := by
      ext n
      field_simp [ne_of_gt ((hlam n).1 2)]
    rw [heq] at hh
    simpa using hh
  refine ⟨hr2, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr2
    · intro n
      exact div_nonneg ((hlam n).1 3).le ((hlam n).1 0).le
    · intro n
      apply (div_le_div_iff₀ ((hlam n).1 0) ((hlam n).1 1)).mpr
      have hh := mul_nonneg ((hlam n).1 3).le (sub_nonneg.mpr (hlam n).2.1)
      nlinarith only [hh]
  · have hh := htail.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [inv_div, inv_one] using hh

theorem original_plane_scaled_error_tends_zero (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n)) -
      boundaryGameValue (tailFrame (V n)) (tailFrame_orthonormal (V n) (hV n))) Filter.atTop (nhds 0) := by
  obtain ⟨hr2, _, hrdc⟩ := spectral_inverse_ratio_limits lam hlam hgap htail
  have hlo : Filter.Tendsto (fun n => -(lam n 3 / lam n 1) * gamma ^ 2) Filter.atTop (nhds 0) := by
    simpa using hr2.neg.mul_const (gamma ^ 2)
  have hone : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hhi : Filter.Tendsto (fun n => (lam n 2 / lam n 3 - 1) * gamma) Filter.atTop (nhds 0) := by
    simpa using (hrdc.sub hone).mul_const gamma
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro n
    exact (original_plane_error_bounds (lam n) (hlam n) (V n) (hV n)).1
  · intro n
    exact (original_plane_error_bounds (lam n) (hlam n) (V n) (hV n)).2

theorem scaled_classicalY_formula (lam : Fin 4 → ℝ) (hp : ∀ i, 0 < lam i) :
    (lam 3)⁻¹ * classicalY lam =
      3 * (lam 3 / lam 0 + lam 3 / lam 1 + lam 3 / lam 2 + 1) /
      ((lam 3 / lam 0) * (lam 3 / lam 1) + (lam 3 / lam 0) * (lam 3 / lam 2) +
        lam 3 / lam 0 + (lam 3 / lam 1) * (lam 3 / lam 2) + lam 3 / lam 1 + lam 3 / lam 2) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hE2 : 0 < spectrumE2 lam := by unfold spectrumE2; positivity
  have hden : 0 < (lam 3 / lam 0) * (lam 3 / lam 1) + (lam 3 / lam 0) * (lam 3 / lam 2) +
      lam 3 / lam 0 + (lam 3 / lam 1) * (lam 3 / lam 2) + lam 3 / lam 1 + lam 3 / lam 2 := by positivity
  unfold classicalY
  field_simp
  unfold spectrumE2 spectrumE3
  ring

theorem scaled_classicalY_tends_six (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (hgap : Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (lam n 3)⁻¹ * classicalY (lam n)) Filter.atTop (nhds 6) := by
  obtain ⟨hr2,hr1,_⟩ := spectral_inverse_ratio_limits lam hlam hgap htail
  have hone : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hnum : Filter.Tendsto
      (fun n => 3 * (lam n 3 / lam n 0 + lam n 3 / lam n 1 + lam n 3 / lam n 2 + 1))
      Filter.atTop (nhds 6) := by
    convert (((hr1.add hr2).add htail).add hone).const_mul 3 using 1 <;> norm_num
  have hden : Filter.Tendsto
      (fun n => (lam n 3 / lam n 0) * (lam n 3 / lam n 1) +
        (lam n 3 / lam n 0) * (lam n 3 / lam n 2) + lam n 3 / lam n 0 +
        (lam n 3 / lam n 1) * (lam n 3 / lam n 2) + lam n 3 / lam n 1 + lam n 3 / lam n 2)
      Filter.atTop (nhds 1) := by
    simpa using (((((hr1.mul hr2).add (hr1.mul htail)).add hr1).add (hr2.mul htail)).add hr2).add htail
  have hh := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun n => (lam n 3)⁻¹ * classicalY (lam n)) =
      (fun n => 3 * (lam n 3 / lam n 0 + lam n 3 / lam n 1 + lam n 3 / lam n 2 + 1) /
        ((lam n 3 / lam n 0) * (lam n 3 / lam n 1) + (lam n 3 / lam n 0) * (lam n 3 / lam n 2) +
          lam n 3 / lam n 0 + (lam n 3 / lam n 1) * (lam n 3 / lam n 2) + lam n 3 / lam n 1 + lam n 3 / lam n 2)) := by
    ext n
    exact scaled_classicalY_formula (lam n) (hlam n).1
  rw [heq]
  simpa using hh

noncomputable def orientedNormalized (lam : Fin 4 → ℝ) (V : Mat4) : ℝ :=
  bestPair (orbitKernel lam V) / classicalY lam

theorem oriented_normalized_scaled_identity (lam : Fin 4 → ℝ) (hp : ∀ i, 0 < lam i) (V : Mat4) :
    orientedNormalized lam V * ((lam 3)⁻¹ * classicalY lam) =
      (lam 3)⁻¹ * bestPair (orbitKernel lam V) := by
  have hY := ne_of_gt (classicalY_pos lam hp)
  unfold orientedNormalized
  field_simp

theorem normalized_orientation_value_iff (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => orientedNormalized (lam n) (V n)) Filter.atTop (nhds cStar) ↔
    Filter.Tendsto (fun n => boundaryGameValue (tailFrame (V n))
      (tailFrame_orthonormal (V n) (hV n))) Filter.atTop (nhds gamma) := by
  have herror := original_plane_scaled_error_tends_zero lam hlam V hV hgap htail
  have hY := scaled_classicalY_tends_six lam hlam hgap htail
  have hconst : cStar * 6 = gamma := by unfold cStar gamma; ring
  constructor
  · intro hf
    have hscaled := hf.mul hY
    have heq : (fun n => orientedNormalized (lam n) (V n) * ((lam n 3)⁻¹ * classicalY (lam n))) =
        (fun n => (lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n))) := by
      ext n
      exact oriented_normalized_scaled_identity (lam n) (hlam n).1 (V n)
    rw [heq,hconst] at hscaled
    have hh := hscaled.sub herror
    have heq2 : (fun n => (lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n)) -
        ((lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n)) -
          boundaryGameValue (tailFrame (V n)) (tailFrame_orthonormal (V n) (hV n)))) =
        (fun n => boundaryGameValue (tailFrame (V n)) (tailFrame_orthonormal (V n) (hV n))) := by
      ext n
      ring
    rw [heq2] at hh
    simpa using hh
  · intro hB
    have hscaled := hB.add herror
    have heq : (fun n => boundaryGameValue (tailFrame (V n)) (tailFrame_orthonormal (V n) (hV n)) +
        ((lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n)) -
          boundaryGameValue (tailFrame (V n)) (tailFrame_orthonormal (V n) (hV n)))) =
        (fun n => (lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n))) := by
      ext n
      ring
    rw [heq] at hscaled
    have hh := hscaled.div hY (by norm_num : (6 : ℝ) ≠ 0)
    change Filter.Tendsto
      (fun n => ((lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n))) /
        ((lam n 3)⁻¹ * classicalY (lam n))) Filter.atTop (nhds ((gamma + 0) / 6)) at hh
    have heq2 : (fun n => ((lam n 3)⁻¹ * bestPair (orbitKernel (lam n) (V n))) /
        ((lam n 3)⁻¹ * classicalY (lam n))) = (fun n => orientedNormalized (lam n) (V n)) := by
      ext n
      have h3 := ne_of_gt ((hlam n).1 3)
      have hY0 := ne_of_gt (classicalY_pos (lam n) (hlam n).1)
      unfold orientedNormalized
      field_simp
    rw [heq2] at hh
    simpa only [add_zero, gamma_relation] using hh

/-- Actual normalized near-maximality is equivalent to extremality of the
tail-plane boundary game, for every sequence satisfying the C08 ratios. -/
theorem normalized_orientation_boundary_iff (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (V : ℕ → Mat4) (hV : ∀ n, realOrthogonal (V n))
    (hgap : Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => normalizedWorst (lam n) - orientedNormalized (lam n) (V n))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => boundaryGameValue (tailFrame (V n))
      (tailFrame_orthonormal (V n) (hV n))) Filter.atTop (nhds gamma) := by
  have hrho := spectral_sharpness_sufficiency lam hlam hgap htail
  rw [← normalized_orientation_value_iff lam hlam V hV hgap htail]
  constructor
  · intro hdiff
    have hh := hrho.sub hdiff
    have heq : (fun n => normalizedWorst (lam n) -
        (normalizedWorst (lam n) - orientedNormalized (lam n) (V n))) =
        (fun n => orientedNormalized (lam n) (V n)) := by ext n; ring
    rw [heq] at hh
    simpa using hh
  · intro hf
    simpa using hrho.sub hf

#print axioms normalized_orientation_boundary_iff
#print axioms normalized_orientation_value_iff
#print axioms scaled_classicalY_tends_six
#print axioms original_plane_scaled_error_tends_zero
#print axioms inverse_orbit_plane_error
#print axioms inverse_orbit_plane_upper
#print axioms inverse_orbit_plane_lower
#print axioms plane_scaled_regularized_lower

end PriceOfChoosingTwo
