import PriceOfChoosingTwo.MatrixBridge
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! Additional spectral sufficiency work. MatrixBridge remains frozen. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Adding a positive semidefinite increment decreases inverse trace for
real positive definite 2-by-2 matrices. -/
theorem two_by_two_inverse_trace_add_le (A B : Mat2)
    (hA : A.PosDef) (hB : B.PosSemidef) :
    Matrix.trace (A+B)⁻¹ ≤ Matrix.trace A⁻¹ := by
  have hAs : A 1 0 = A 0 1 := by
    have hh := congrArg (fun M : Mat2 => M 0 1) hA.isHermitian
    simpa [Matrix.conjTranspose] using hh
  have hBs : B 1 0 = B 0 1 := by
    have hh := congrArg (fun M : Mat2 => M 0 1) hB.isHermitian
    simpa [Matrix.conjTranspose] using hh
  have hD := hA.det_pos
  have hAB := (hA.add_posSemidef hB).det_pos
  have hE := hB.det_nonneg
  have hT : 0 < A 0 0 + A 1 1 := add_pos hA.diag_pos hA.diag_pos
  have hquad1 := hB.dotProduct_mulVec_nonneg (![A 0 1, -A 0 0] : Fin 2 → ℝ)
  have hquad2 := hB.dotProduct_mulVec_nonneg (![A 1 1, -A 0 1] : Fin 2 → ℝ)
  norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, hBs] at hquad1 hquad2
  have hprod := mul_nonneg hT.le hE
  have hid :
      (A 0 0 + A 1 1)*(A+B).det -
        ((A+B) 0 0+(A+B) 1 1)*A.det =
      (B 1 1*(A 0 0)^2 - 2*A 0 0*A 0 1*B 0 1 + B 0 0*(A 0 1)^2) +
      (B 0 0*(A 1 1)^2 - 2*A 0 1*A 1 1*B 0 1 + B 1 1*(A 0 1)^2) +
      (A 0 0+A 1 1)*B.det := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, hAs, hBs]
    ring
  rw [boundary_any_two_inverse_trace, boundary_any_two_inverse_trace]
  apply (div_le_div_iff₀ hAB hD).mpr
  nlinarith only [hid,hquad1,hquad2,hprod]

#print axioms two_by_two_inverse_trace_add_le

theorem orbitKernel_entry (lam : Fin 4 → ℝ) (V : Mat4) (i j : Fin 4) :
    orbitKernel lam V i j = ∑ k : Fin 4, V k i * lam k * V k j := by
  unfold orbitKernel
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_diagonal]
  rfl

theorem inverse_orbit_tail_decomposition (a b c d : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hcd : c ≤ d) (V : Mat4) :
    ∃ E : Mat4, E.PosSemidef ∧
      orbitKernel ![a,b,c,d] V = c • boundaryProjector (tailFrame V) + E := by
  let E := orbitKernel ![a,b,0,d-c] V
  have hdiag : (Matrix.diagonal (![a,b,0,d-c] : Fin 4 → ℝ)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] <;> linarith
  have hE : E.PosSemidef := by
    have hh := hdiag.conjTranspose_mul_mul_same V
    simpa [E,orbitKernel,Matrix.conjTranspose] using hh
  refine ⟨E,hE,?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, orbitKernel_entry]
  change _ = c * boundaryProjector (tailFrame V) i j + orbitKernel ![a,b,0,d-c] V i j
  rw [orbitKernel_entry]
  norm_num [boundaryProjector,tailFrame,Matrix.mul_apply,Matrix.submatrix,
    Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]
  simp only [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
  ring

/-- The complete finite-spectrum matrix upper bound needed for C08
sufficiency, in inverse eigenvalue coordinates. -/
theorem inverse_orbit_best_upper (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (V : Mat4) (hV : realOrthogonal V) :
    bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) ≤ gamma/c := by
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
  obtain ⟨j,hdet,hbound⟩ := boundary_frame_upper_bound (tailFrame V) (tailFrame_orthonormal V hV)
  let Q := (boundaryProjector (tailFrame V)).submatrix (pairEmbedding j) (pairEmbedding j)
  let F := E.submatrix (pairEmbedding j) (pairEmbedding j)
  have hQpsd : Q.PosSemidef := by
    have hh := Matrix.posSemidef_self_mul_conjTranspose (tailFrame V)
    have hfull : (boundaryProjector (tailFrame V)).PosSemidef := by
      simpa [boundaryProjector, Matrix.conjTranspose] using hh
    exact hfull.submatrix _
  have hQ : Q.PosDef := hQpsd.posDef_iff_det_ne_zero.mpr (ne_of_gt hdet)
  have hF : F.PosSemidef := hE.submatrix _
  have hQscaled : (c • Q).PosDef := hQ.smul hc
  have hmono := two_by_two_inverse_trace_add_le (c • Q) F hQscaled hF
  have hL : K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j) = c • Q + F := by
    rw [hinv,hdecomp]
    rfl
  have hscaling := two_inverse_trace_smul Q c (ne_of_gt hc)
  have hpay : inversePairPayoff K⁻¹ j ≤ gamma/c := by
    unfold inversePairPayoff
    rw [hL]
    calc
      Matrix.trace ((c • Q+F)⁻¹) ≤ Matrix.trace ((c • Q)⁻¹) := hmono
      _ = c⁻¹ * Matrix.trace Q⁻¹ := hscaling
      _ ≤ gamma/c := by
        have hh := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc.le)
        simpa [boundaryInverseTrace,Q,div_eq_mul_inv,mul_comm] using hh
  have hmin : bestPair K ≤ residual K j.rev := by
    unfold bestPair
    apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
    exact ⟨j.rev, Finset.mem_univ _, le_rfl⟩
  rw [residual_inverse_complement K hK j.rev, Fin.rev_rev] at hmin
  exact le_trans hmin hpay

#print axioms inverse_orbit_tail_decomposition
#print axioms inverse_orbit_best_upper

theorem inverse_worst_upper (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    worstOrientationBest ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] ≤ gamma/c := by
  unfold worstOrientationBest
  apply csSup_le
  · refine ⟨bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] 1), 1, ?_, rfl⟩
    simp [realOrthogonal]
  · rintro v ⟨V,hV,rfl⟩
    exact inverse_orbit_best_upper a b c d ha hab hbc hcd V hV

theorem ordered_spectral_scalar_bound (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    gamma*e2four a b c d/(3*c*sum4 a b c d) ≤
      cStar+4*cStar*(b/c)+cStar*(1-c/d) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  let S := sum4 a b c d
  let P := e2four a b c d
  have hS : 0 < S := by dsimp [S,sum4]; positivity
  have hg1 : 0 ≤ d*(a*(c-b)+b*(c-a)) := by
    apply mul_nonneg hd.le
    exact add_nonneg (mul_nonneg ha.le (by linarith)) (mul_nonneg hb.le (by linarith))
  have hg2 : 0 ≤ 2*d*(2*b-a-b)*(c+d) := by
    apply mul_nonneg
    · apply mul_nonneg (by positivity)
      linarith
    · positivity
  have hg3 : 0 ≤ 4*d*b*(S-c-d) := by
    apply mul_nonneg (by positivity)
    dsimp [S,sum4]
    linarith
  have hg4 : 0 ≤ c*(S-d)*(d-c) := by
    apply mul_nonneg
    · apply mul_nonneg hc.le
      dsimp [S,sum4]
      linarith
    · linarith
  have hclear : 0 ≤ 4*b*d*S+c*S*(d-c)-2*d*P+c*d*S := by
    dsimp [S,P,sum4,e2four] at *
    nlinarith only [hg1,hg2,hg3,hg4]
  have hcp : 0 < cStar := by unfold cStar; positivity
  have hconst : gamma=6*cStar := by unfold gamma cStar; ring
  have hid :
      (cStar+4*cStar*(b/c)+cStar*(1-c/d)-gamma*P/(3*c*S))*(c*S*d) =
        cStar*(4*b*d*S+c*S*(d-c)-2*d*P+c*d*S) := by
    rw [hconst]
    field_simp
    ring
  have hnonneg := mul_nonneg hcp.le hclear
  have hmult : 0 < c*S*d := by positivity
  change gamma*P/(3*c*S) ≤ _
  nlinarith only [hid,hnonneg,hmult]

theorem reciprocal_normalized_upper (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    normalizedWorst ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] ≤
      cStar+4*cStar*(b/c)+cStar*(1-c/d) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  have hY := classicalY_pos _ hpos
  have hP : 0 < e2four a b c d := by unfold e2four; positivity
  have hS : 0 < sum4 a b c d := by unfold sum4; positivity
  unfold normalizedWorst
  calc
    worstOrientationBest ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] / classicalY ![a⁻¹,b⁻¹,c⁻¹,d⁻¹]
      ≤ (gamma/c) / classicalY ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] :=
        div_le_div_of_nonneg_right (inverse_worst_upper a b c d ha hab hbc hcd) hY.le
    _ = gamma*e2four a b c d/(3*c*sum4 a b c d) := by
      rw [reciprocal_classicalY a b c d ha hb hc hd]
      field_simp
    _ ≤ _ := ordered_spectral_scalar_bound a b c d ha hab hbc hcd

#print axioms inverse_worst_upper
#print axioms ordered_spectral_scalar_bound
#print axioms reciprocal_normalized_upper

theorem universal_normalized_spectral_upper (lam : Fin 4 → ℝ)
    (hlam : positiveOrderedSpectrum lam) :
    normalizedWorst lam ≤ cStar+4*cStar*(lam 2/lam 1)+cStar*(1-lam 3/lam 2) := by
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
  have hh := reciprocal_normalized_upper a b c d ha hab hbc hcd
  rw [hvec] at hh
  have hrat1 : b/c = lam 2/lam 1 := by dsimp [b,c]; field_simp
  have hrat2 : c/d = lam 3/lam 2 := by dsimp [c,d]; field_simp
  simpa only [hrat1,hrat2] using hh

/-- Sufficiency direction of frozen C08, with the original matrix ratio and
the exact two spectral ratio limits. No leading-eigenvalue limit is assumed. -/
theorem spectral_sharpness_sufficiency (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (hgap : Filter.Tendsto (fun n => lam n 2/lam n 1) Filter.atTop (nhds 0))
    (htail : Filter.Tendsto (fun n => lam n 3/lam n 2) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => normalizedWorst (lam n)) Filter.atTop (nhds cStar) := by
  have hlim : Filter.Tendsto
      (fun n => cStar+4*cStar*(lam n 2/lam n 1)+cStar*(1-lam n 3/lam n 2))
      Filter.atTop (nhds cStar) := by
    have hone : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have hconst : Filter.Tendsto (fun _ : ℕ => cStar) Filter.atTop (nhds cStar) := tendsto_const_nhds
    have hb := hgap.const_mul (4*cStar)
    have hc := (hone.sub htail).const_mul cStar
    simpa using (hconst.add hb).add hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    exact (normalizedWorst_strict (lam n) (hlam n)).le
  · intro n
    exact universal_normalized_spectral_upper (lam n) (hlam n)

#print axioms universal_normalized_spectral_upper
#print axioms spectral_sharpness_sufficiency

end PriceOfChoosingTwo
