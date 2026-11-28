import PriceOfChoosingTwo.OriginalDefinitions
import PriceOfChoosingTwo.Reduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.StarOrdered
import PriceOfChoosingTwo.Boundary

/-! Explicit real 4-by-4 realization bridge, developed separately from the
frozen scalar modules. No unproved bridge is introduced as an axiom. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def protectingOrientation (r q t : ℝ) : Mat4 :=
  !![q, 0, r, t; -r, t, q, 0; q, 0, r, -t; r, t, -q, 0]

theorem protectingOrientation_transpose_mul (r q t : ℝ)
    (hrq : r ^ 2 + q ^ 2 = 1 / 2) (ht : t ^ 2 = 1 / 2) :
    (protectingOrientation r q t).transpose * protectingOrientation r q t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [protectingOrientation, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    nlinarith only [hrq, ht]

theorem protectingOrientation_mul_transpose (r q t : ℝ)
    (hrq : r ^ 2 + q ^ 2 = 1 / 2) (ht : t ^ 2 = 1 / 2) :
    protectingOrientation r q t * (protectingOrientation r q t).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [protectingOrientation, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    nlinarith only [hrq, ht]

noncomputable def orientedInverse (a b c d r q t : ℝ) : Mat4 :=
  protectingOrientation r q t * Matrix.diagonal ![a,b,c,d] *
    (protectingOrientation r q t).transpose

noncomputable def structuredInverse (a b c d s k : ℝ) : Mat4 :=
  !![(s+d)/2, k/2, (s-d)/2, -k/2;
     k/2, (a+b+c-s)/2, k/2, (b-a-c+s)/2;
     (s-d)/2, k/2, (s+d)/2, -k/2;
     -k/2, (b-a-c+s)/2, -k/2, (a+b+c-s)/2]

theorem orientedInverse_structured (a b c d r q t : ℝ)
    (hrq : r ^ 2 + q ^ 2 = 1 / 2) (ht : t ^ 2 = 1 / 2) :
    orientedInverse a b c d r q t =
      structuredInverse a b c d (a + 2*r^2*(c-a)) (2*r*q*(c-a)) := by
  have hq : q ^ 2 = 1/2-r^2 := by linarith
  have hprod : protectingOrientation r q t * Matrix.diagonal ![a,b,c,d] =
      fun i j => protectingOrientation r q t i j * ![a,b,c,d] j := by
    ext i j
    exact Matrix.mul_diagonal _ _ _ _
  unfold orientedInverse
  rw [hprod]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [protectingOrientation, structuredInverse, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
    ring_nf <;> try simp only [hq, ht] <;> ring

/-- A direct 2-by-2 inverse/trace computation, valid whenever the determinant
is nonzero. No positive-definite or Schur-complement theorem is assumed. -/
theorem trace_inverse_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) :
    Matrix.trace A⁻¹ =
      (A 0 0 + A 1 1) / (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp [Matrix.trace, Fin.sum_univ_succ, Ring.inverse_eq_inv]
  ring

#print axioms protectingOrientation_transpose_mul
#print axioms protectingOrientation_mul_transpose
#print axioms orientedInverse_structured
#print axioms trace_inverse_two

noncomputable def inversePairPayoff (L : Mat4) (i : Fin 6) : ℝ :=
  Matrix.trace (L.submatrix (pairEmbedding i) (pairEmbedding i))⁻¹

def protectingDenominator (a b c d s : ℝ) :=
  a*c+a*d+b*d+c*d+(b-d)*s

theorem structured_pair_determinant (a b c d s k : ℝ)
    (hk : k^2 = (s-a)*(c-s)) (i : Fin 6) :
    let A := (structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)
    A 0 0 * A 1 1 - A 0 1 * A 1 0 =
      ![protectingDenominator a b c d s / 4, d*s,
        protectingDenominator a b c d s / 4, protectingDenominator a b c d s / 4,
        b*(a+c-s), protectingDenominator a b c d s / 4] i := by
  fin_cases i <;>
    norm_num [structuredInverse, pairEmbedding, Matrix.submatrix, protectingDenominator,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    nlinarith only [hk]

theorem structured_pair_numerator (a b c d s k : ℝ) (i : Fin 6) :
    let A := (structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)
    A 0 0 + A 1 1 =
      ![(a+b+c+d)/2, d+s, (a+b+c+d)/2, (a+b+c+d)/2,
        b+(a+c-s), (a+b+c+d)/2] i := by
  fin_cases i <;>
    norm_num [structuredInverse, pairEmbedding, Matrix.submatrix,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

/-- All six inverse principal-block payoffs of the explicit structured matrix. -/
theorem structured_inverse_pair_payoffs (a b c d s k : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (has : a ≤ s) (hsc : s ≤ c) (hk : k^2 = (s-a)*(c-s)) (i : Fin 6) :
    inversePairPayoff (structuredInverse a b c d s k) i =
      ![2*(a+b+c+d)/protectingDenominator a b c d s, 1/d+1/s,
        2*(a+b+c+d)/protectingDenominator a b c d s,
        2*(a+b+c+d)/protectingDenominator a b c d s, 1/b+1/(a+c-s),
        2*(a+b+c+d)/protectingDenominator a b c d s] i := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hv : 0 < a+c-s := by linarith
  have hE : 0 < protectingDenominator a b c d s := by
    have hbase : 0 < (a+b)*(c+d) := by positivity
    have hmon : 0 ≤ (d-b)*(c-s) := mul_nonneg (by linarith) (by linarith)
    dsimp [protectingDenominator]
    nlinarith only [hbase, hmon]
  have hdet := structured_pair_determinant a b c d s k hk i
  have hnum := structured_pair_numerator a b c d s k i
  dsimp only at hdet hnum
  have hnonzero :
      ((structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)) 0 0 *
        ((structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)) 1 1 -
      ((structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)) 0 1 *
        ((structuredInverse a b c d s k).submatrix (pairEmbedding i) (pairEmbedding i)) 1 0 ≠ 0 := by
    rw [hdet]
    apply ne_of_gt
    fin_cases i <;> norm_num <;> positivity
  unfold inversePairPayoff
  rw [trace_inverse_two _ hnonzero, hnum, hdet]
  fin_cases i <;> norm_num <;>
    field_simp [ne_of_gt hd, ne_of_gt hs, ne_of_gt hb, ne_of_gt hv, ne_of_gt hE] <;> ring

#print axioms structured_inverse_pair_payoffs

/-- Every admissible scalar parameter is realized by a real orthogonal matrix,
including the repeated-eigenvalue endpoint a=c. -/
theorem structured_inverse_realization (a b c d s : ℝ)
    (hac : a ≤ c) (has : a ≤ s) (hsc : s ≤ c) :
    ∃ V : Mat4, ∃ k : ℝ, realOrthogonal V ∧
      orbitKernel ![a,b,c,d] V = structuredInverse a b c d s k ∧
      k^2 = (s-a)*(c-s) := by
  let t : ℝ := Real.sqrt (1/2)
  have ht : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
  by_cases heq : a = c
  · have hsa : s = a := by linarith
    refine ⟨(protectingOrientation 0 t t).transpose, 0, ?_, ?_, ?_⟩
    · simpa [realOrthogonal] using protectingOrientation_mul_transpose 0 t t (by simpa using ht) ht
    · have hm := orientedInverse_structured a b c d 0 t t (by simpa using ht) ht
      simpa [orbitKernel, orientedInverse, hsa] using hm
    · simp [hsa]
  · have hca : 0 < c-a := by
      by_contra hnot
      apply heq
      linarith
    let r : ℝ := Real.sqrt ((s-a)/(2*(c-a)))
    let q : ℝ := Real.sqrt ((c-s)/(2*(c-a)))
    have hr : r^2 = (s-a)/(2*(c-a)) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr has) (by positivity))
    have hq : q^2 = (c-s)/(2*(c-a)) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsc) (by positivity))
    have hrq : r^2+q^2 = 1/2 := by
      rw [hr,hq]
      field_simp
      ring
    have hparam : a+2*r^2*(c-a) = s := by
      rw [hr]
      field_simp
      ring
    refine ⟨(protectingOrientation r q t).transpose, 2*r*q*(c-a), ?_, ?_, ?_⟩
    · simpa [realOrthogonal] using protectingOrientation_mul_transpose r q t hrq ht
    · have hm := orientedInverse_structured a b c d r q t hrq ht
      simpa [orbitKernel, orientedInverse, hparam] using hm
    · calc
        (2*r*q*(c-a))^2 = 4*r^2*q^2*(c-a)^2 := by ring
        _ = (s-a)*(c-s) := by rw [hr,hq]; field_simp; ring

#print axioms structured_inverse_realization

/-- Strict universal six-payoff result for inverse principal blocks. This is
not yet a theorem about the original Schur residual or its supremum. -/
theorem universal_inverse_pair_payoffs (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ V : Mat4, realOrthogonal V ∧ ∀ i : Fin 6,
      cStar*(3*sum4 a b c d/e2four a b c d) <
        inversePairPayoff (orbitKernel ![a,b,c,d] V) i := by
  obtain ⟨s,has,hsc,h1,h2,h3⟩ := universal_reduced_payoffs a b c d ha hab hbc hcd
  obtain ⟨V,k,hV,hL,hk⟩ := structured_inverse_realization a b c d s (le_trans hab hbc) has hsc
  refine ⟨V,hV,?_⟩
  intro i
  rw [hL, structured_inverse_pair_payoffs a b c d s k ha hab hbc hcd has hsc hk i]
  fin_cases i <;> norm_num <;>
    first
    | simpa [sum4, protectingDenominator, one_div] using h1
    | simpa [sum4, protectingDenominator, one_div] using h2
    | simpa [sum4, protectingDenominator, one_div] using h3

#print axioms universal_inverse_pair_payoffs

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

theorem block_residual_trace (A B C D : Mat2) [Invertible A] :
    Matrix.trace (Matrix.fromBlocks A B C D -
      Matrix.fromRows A C * A⁻¹ * Matrix.fromCols A B) =
      Matrix.trace (D-C*A⁻¹*B) := by
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.mul_inv_of_invertible, Matrix.one_mul,
    Matrix.inv_mul_cancel_right_of_invertible]
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.mul_apply]

theorem block_inverse_complement (A B C D : Mat2) [Invertible A]
    [Invertible (Matrix.fromBlocks A B C D)] :
    ((Matrix.fromBlocks A B C D)⁻¹.toBlocks₂₂)⁻¹ = D-C*A⁻¹*B := by
  letI := Matrix.invertibleOfFromBlocks₁₁Invertible A B C D
  letI : Invertible (D-C*A⁻¹*B) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (inferInstance : Invertible (D-C*⅟A*B))
  have hinv := Matrix.invOf_fromBlocks₁₁_eq A B C D
  have h22 := congrArg Matrix.toBlocks₂₂ hinv
  simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv] at h22
  rw [h22, Matrix.inv_inv_of_invertible]

def pairSplitFun (i : Fin 6) : Fin 2 ⊕ Fin 2 → Fin 4 :=
  Sum.elim (pairEmbedding i) (pairEmbedding i.rev)

theorem pairSplitFun_bijective (i : Fin 6) : Function.Bijective (pairSplitFun i) := by
  fin_cases i <;> decide

noncomputable def pairSplit (i : Fin 6) : (Fin 2 ⊕ Fin 2) ≃ Fin 4 :=
  Equiv.ofBijective (pairSplitFun i) (pairSplitFun_bijective i)

theorem pairEmbedding_injective (i : Fin 6) : Function.Injective (pairEmbedding i) := by
  fin_cases i <;> decide

#print axioms block_residual_trace
#print axioms block_inverse_complement

theorem residual_inverse_complement (K : Mat4) (hK : K.PosDef) (i : Fin 6) :
    residual K i = inversePairPayoff K⁻¹ i.rev := by
  let e := pairSplit i
  let A := K.submatrix (pairEmbedding i) (pairEmbedding i)
  let B := K.submatrix (pairEmbedding i) (pairEmbedding i.rev)
  let C := K.submatrix (pairEmbedding i.rev) (pairEmbedding i)
  let D := K.submatrix (pairEmbedding i.rev) (pairEmbedding i.rev)
  letI : Invertible K := hK.isUnit.invertible
  letI : Invertible A := (hK.submatrix (pairEmbedding_injective i)).isUnit.invertible
  have hM : Matrix.fromBlocks A B C D = K.submatrix e e := by
    ext (x | x) (y | y) <;> rfl
  letI : Invertible (K.submatrix e e) := Matrix.submatrixEquivInvertible K e e
  letI : Invertible (Matrix.fromBlocks A B C D) :=
    Invertible.copy (inferInstance : Invertible (K.submatrix e e)) _ hM
  have h22 : ((Matrix.fromBlocks A B C D)⁻¹).toBlocks₂₂ =
      K⁻¹.submatrix (pairEmbedding i.rev) (pairEmbedding i.rev) := by
    rw [hM, Matrix.inv_submatrix_equiv]
    rfl
  have hcomp := block_inverse_complement A B C D
  rw [h22] at hcomp
  have hres :
      (K - K.submatrix id (pairEmbedding i) * A⁻¹ *
        K.submatrix (pairEmbedding i) id).submatrix e e =
      Matrix.fromBlocks A B C D - Matrix.fromRows A C * A⁻¹ * Matrix.fromCols A B := by
    ext (x | x) (y | y) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix, Matrix.fromRows,
        Matrix.fromCols, Matrix.fromBlocks, A, B, C, D, e, pairSplit, pairSplitFun]
  have htrace (M : Mat4) : Matrix.trace (M.submatrix e e) = Matrix.trace M := by
    exact Equiv.sum_comp e (fun j => M j j)
  unfold residual inversePairPayoff
  rw [← htrace, hres, block_residual_trace, ← hcomp]

#print axioms residual_inverse_complement

theorem orthogonal_orbit_posDef (lam : Fin 4 → ℝ) (hlam : ∀ i, 0 < lam i)
    (V : Mat4) (hV : realOrthogonal V) : (orbitKernel lam V).PosDef := by
  letI : Invertible V := Matrix.invertibleOfLeftInverse V V.transpose hV
  have hdiag := Matrix.PosDef.diagonal hlam
  have hcong := hdiag.conjTranspose_mul_mul_same
    (B := V) (Matrix.mulVec_injective_of_isUnit (isUnit_of_invertible V))
  simpa [orbitKernel, Matrix.conjTranspose] using hcong

theorem orthogonal_orbit_inverse (lam : Fin 4 → ℝ) (hlam : ∀ i, lam i ≠ 0)
    (V : Mat4) (hV : realOrthogonal V) :
    (orbitKernel lam V)⁻¹ = orbitKernel (fun i => (lam i)⁻¹) V := by
  have hVi : V⁻¹ = V.transpose := Matrix.inv_eq_left_inv hV
  have hVti : (V.transpose)⁻¹ = V := Matrix.inv_eq_right_inv hV
  have hd : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i => (lam i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [hlam]
    · simp [Matrix.diagonal_apply, hij]
  unfold orbitKernel
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hVi, hVti, hd]
  simp only [Matrix.mul_assoc]

#print axioms orthogonal_orbit_posDef
#print axioms orthogonal_orbit_inverse

theorem universal_reciprocal_residuals (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ V : Mat4, realOrthogonal V ∧ ∀ i : Fin 6,
      cStar*(3*sum4 a b c d/e2four a b c d) <
        residual (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) i := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three] <;> positivity
  obtain ⟨V,hV,hpay⟩ := universal_inverse_pair_payoffs a b c d ha hab hbc hcd
  have hK := orthogonal_orbit_posDef _ hpos V hV
  have hinv := orthogonal_orbit_inverse _ (fun i => ne_of_gt (hpos i)) V hV
  have hv : (fun i => ((![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i)⁻¹) = ![a,b,c,d] := by
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three]
  rw [hv] at hinv
  refine ⟨V,hV,?_⟩
  intro i
  rw [residual_inverse_complement _ hK i, hinv]
  exact hpay i.rev

theorem reciprocal_classicalY (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    classicalY ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] = 3*sum4 a b c d/e2four a b c d := by
  have hP : 0 < e2four a b c d := by unfold e2four; positivity
  have h2 : spectrumE2 ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] = e2four a b c d/(a*b*c*d) := by
    norm_num [spectrumE2, Matrix.cons_val_two, Matrix.cons_val_three]
    field_simp
    unfold e2four
    ring
  have h3 : spectrumE3 ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] = sum4 a b c d/(a*b*c*d) := by
    norm_num [spectrumE3, Matrix.cons_val_two, Matrix.cons_val_three]
    field_simp
    unfold sum4
    ring
  unfold classicalY
  rw [h2,h3]
  field_simp

#print axioms universal_reciprocal_residuals
#print axioms reciprocal_classicalY

theorem universal_original_residuals (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam) :
    ∃ V : Mat4, realOrthogonal V ∧ ∀ i : Fin 6,
      cStar * classicalY lam < residual (orbitKernel lam V) i := by
  obtain ⟨hpos,h10,h21,h32⟩ := hlam
  let a := (lam 0)⁻¹
  let b := (lam 1)⁻¹
  let c := (lam 2)⁻¹
  let d := (lam 3)⁻¹
  have ha : 0 < a := inv_pos.mpr (hpos 0)
  have hb : 0 < b := inv_pos.mpr (hpos 1)
  have hc : 0 < c := inv_pos.mpr (hpos 2)
  have hd : 0 < d := inv_pos.mpr (hpos 3)
  have hab : a ≤ b := by simpa [a,b,one_div] using one_div_le_one_div_of_le (hpos 1) h10
  have hbc : b ≤ c := by simpa [b,c,one_div] using one_div_le_one_div_of_le (hpos 2) h21
  have hcd : c ≤ d := by simpa [c,d,one_div] using one_div_le_one_div_of_le (hpos 3) h32
  have hvec : (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) = lam := by
    ext i
    fin_cases i <;> simp [a,b,c,d,Matrix.cons_val_two,Matrix.cons_val_three]
  obtain ⟨V,hV,hres⟩ := universal_reciprocal_residuals a b c d ha hab hbc hcd
  have hY := reciprocal_classicalY a b c d ha hb hc hd
  rw [hvec] at hY hres
  exact ⟨V,hV,by simpa only [hY] using hres⟩

#print axioms universal_original_residuals

theorem residual_le_trace (K : Mat4) (hK : K.PosDef) (i : Fin 6) :
    residual K i ≤ Matrix.trace K := by
  have hA := hK.submatrix (pairEmbedding_injective i)
  have hproj := hA.inv.posSemidef.conjTranspose_mul_mul_same (K.submatrix (pairEmbedding i) id)
  have hrows : (K.submatrix (pairEmbedding i) id).conjTranspose =
      K.submatrix id (pairEmbedding i) := by
    simpa only [Matrix.conjTranspose_submatrix] using
      congrArg (fun M : Mat4 => M.submatrix id (pairEmbedding i)) hK.isHermitian
  rw [hrows] at hproj
  have hnonneg := hproj.trace_nonneg
  unfold residual
  rw [Matrix.trace_sub]
  linarith

theorem bestPair_le_trace (K : Mat4) (hK : K.PosDef) : bestPair K ≤ Matrix.trace K := by
  have hle : bestPair K ≤ residual K 0 := by
    unfold bestPair
    apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
    exact ⟨0, Finset.mem_univ _, le_rfl⟩
  exact le_trans hle (residual_le_trace K hK 0)

theorem orthogonal_orbit_trace (lam : Fin 4 → ℝ) (V : Mat4) (hV : realOrthogonal V) :
    Matrix.trace (orbitKernel lam V) = Matrix.trace (Matrix.diagonal lam) := by
  have hVV : V*V.transpose = 1 := mul_eq_one_comm.mp hV
  unfold orbitKernel
  rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]

theorem orbit_best_bddAbove (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) :
    BddAbove {v : ℝ | ∃ V : Mat4, realOrthogonal V ∧ v=bestPair (orbitKernel lam V)} := by
  refine ⟨Matrix.trace (Matrix.diagonal lam), ?_⟩
  rintro v ⟨V,hV,rfl⟩
  calc
    bestPair (orbitKernel lam V) ≤ Matrix.trace (orbitKernel lam V) :=
      bestPair_le_trace _ (orthogonal_orbit_posDef lam hpos V hV)
    _ = Matrix.trace (Matrix.diagonal lam) := orthogonal_orbit_trace lam V hV

theorem sharpMatrixComparison : SharpMatrixComparison := by
  intro lam hlam
  obtain ⟨V,hV,hres⟩ := universal_original_residuals lam hlam
  have hstrict : cStar*classicalY lam < bestPair (orbitKernel lam V) := by
    unfold bestPair
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    intro i hi
    exact hres i
  apply lt_of_lt_of_le hstrict
  exact le_csSup (orbit_best_bddAbove lam hlam.1) ⟨V,hV,rfl⟩

#print axioms residual_le_trace
#print axioms orbit_best_bddAbove
#print axioms sharpMatrixComparison

noncomputable def twoLevelSpectrum (eps : ℝ) : Fin 4 → ℝ := ![1,1,eps,eps]

noncomputable def tailFrame (V : Mat4) : BoundaryFrame :=
  V.transpose.submatrix id ![2,3]

theorem tailFrame_orthonormal (V : Mat4) (hV : realOrthogonal V) :
    (tailFrame V).transpose * tailFrame V = 1 := by
  have hVV : V*V.transpose=1 := mul_eq_one_comm.mp hV
  ext i j
  have hij := congrArg (fun M : Mat4 => M (![2,3] i) (![2,3] j)) hVV
  fin_cases i <;> fin_cases j <;>
    norm_num [tailFrame, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.submatrix] at * <;>
    exact hij

theorem twoLevelSpectrum_positive_ordered (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    positiveOrderedSpectrum (twoLevelSpectrum eps) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [twoLevelSpectrum, Matrix.cons_val_two, Matrix.cons_val_three] <;> exact he
  · norm_num [twoLevelSpectrum]
  · simpa [twoLevelSpectrum, Matrix.cons_val_two] using he1
  · simp [twoLevelSpectrum, Matrix.cons_val_two, Matrix.cons_val_three]

theorem twoLevel_scaled_inverse (eps : ℝ) (he : 0 < eps) (V : Mat4) (hV : realOrthogonal V) :
    eps • (orbitKernel (twoLevelSpectrum eps) V)⁻¹ =
      boundaryRegularized (tailFrame V) eps := by
  have hpos : ∀ i, 0 < twoLevelSpectrum eps i := by
    intro i
    fin_cases i <;> norm_num [twoLevelSpectrum, Matrix.cons_val_two, Matrix.cons_val_three] <;> exact he
  rw [orthogonal_orbit_inverse _ (fun i => ne_of_gt (hpos i)) V hV]
  have hVmat : V.transpose*V=1 := hV
  unfold boundaryRegularized
  rw [←hVmat]
  have hprod : V.transpose * Matrix.diagonal (fun i => (twoLevelSpectrum eps i)⁻¹) =
      fun i j => V j i * (twoLevelSpectrum eps j)⁻¹ := by
    ext i j
    exact Matrix.mul_diagonal _ _ _ _
  unfold orbitKernel
  rw [hprod]
  ext i j
  simp only [twoLevelSpectrum, boundaryProjector,
    tailFrame, Matrix.submatrix, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  norm_num [Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
  field_simp
  ring

#print axioms tailFrame_orthonormal
#print axioms twoLevel_scaled_inverse

theorem two_inverse_trace_smul (A : Mat2) (t : ℝ) (ht : t ≠ 0) :
    Matrix.trace ((t • A)⁻¹) = t⁻¹ * Matrix.trace A⁻¹ := by
  rw [boundary_any_two_inverse_trace, boundary_any_two_inverse_trace, Matrix.det_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  by_cases hdet : A.det = 0
  · simp [hdet]
  · field_simp <;> ring

theorem twoLevel_orientation_upper (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1)
    (V : Mat4) (hV : realOrthogonal V) :
    bestPair (orbitKernel (twoLevelSpectrum eps) V) ≤ gamma*eps := by
  let K := orbitKernel (twoLevelSpectrum eps) V
  have hK := orthogonal_orbit_posDef _
    (twoLevelSpectrum_positive_ordered eps he he1).1 V hV
  obtain ⟨j,hdet,hbound⟩ := boundary_regularized_upper_bound
    (tailFrame V) (tailFrame_orthonormal V hV) eps he he1
  have hscale := congrArg
    (fun L : Mat4 => L.submatrix (pairEmbedding j) (pairEmbedding j))
    (twoLevel_scaled_inverse eps he V hV)
  dsimp only at hscale
  change eps • (K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j)) =
    (boundaryRegularized (tailFrame V) eps).submatrix (pairEmbedding j) (pairEmbedding j) at hscale
  have htrace := two_inverse_trace_smul (K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j))
    eps (ne_of_gt he)
  rw [hscale] at htrace
  have hpay : inversePairPayoff K⁻¹ j ≤ gamma*eps := by
    unfold inversePairPayoff
    have hrel : eps * (eps⁻¹ * Matrix.trace
        ((K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j))⁻¹)) =
        Matrix.trace ((K⁻¹.submatrix (pairEmbedding j) (pairEmbedding j))⁻¹) := by
      field_simp
    have hh := mul_le_mul_of_nonneg_left hbound he.le
    rw [htrace] at hh
    nlinarith only [hh,hrel]
  have hmin : bestPair K ≤ residual K j.rev := by
    unfold bestPair
    apply (Finset.inf'_le_iff Finset.univ_nonempty).mpr
    exact ⟨j.rev, Finset.mem_univ _, le_rfl⟩
  have hres := residual_inverse_complement K hK j.rev
  simp only [Fin.rev_rev] at hres
  rw [hres] at hmin
  exact le_trans hmin hpay

theorem twoLevel_worst_upper (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    worstOrientationBest (twoLevelSpectrum eps) ≤ gamma*eps := by
  unfold worstOrientationBest
  apply csSup_le
  · refine ⟨bestPair (orbitKernel (twoLevelSpectrum eps) 1), 1, ?_, rfl⟩
    simp [realOrthogonal]
  · rintro v ⟨V,hV,rfl⟩
    exact twoLevel_orientation_upper eps he he1 V hV

#print axioms twoLevel_worst_upper

theorem classicalY_pos (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) : 0 < classicalY lam := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  unfold classicalY spectrumE2 spectrumE3
  positivity

noncomputable def normalizedWorst (lam : Fin 4 → ℝ) : ℝ :=
  worstOrientationBest lam / classicalY lam

theorem normalizedWorst_strict (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam) :
    cStar < normalizedWorst lam := by
  exact (lt_div_iff₀ (classicalY_pos lam hlam.1)).mpr (sharpMatrixComparison lam hlam)

theorem twoLevel_classicalY (eps : ℝ) :
    classicalY (twoLevelSpectrum eps) = 6*eps*(1+eps)/(1+4*eps+eps^2) := by
  norm_num [classicalY, twoLevelSpectrum, spectrumE2, spectrumE3,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem twoLevel_normalized_upper (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    normalizedWorst (twoLevelSpectrum eps) ≤ cStar+4*cStar*eps := by
  have hY := classicalY_pos _ (twoLevelSpectrum_positive_ordered eps he he1).1
  have hconst : gamma = 6*cStar := by unfold gamma cStar; ring
  have hcp : 0 < cStar := by unfold cStar; positivity
  unfold normalizedWorst
  calc
    worstOrientationBest (twoLevelSpectrum eps) / classicalY (twoLevelSpectrum eps)
      ≤ (gamma*eps) / classicalY (twoLevelSpectrum eps) :=
        div_le_div_of_nonneg_right (twoLevel_worst_upper eps he he1) hY.le
    _ = cStar*(1+4*eps+eps^2)/(1+eps) := by
      rw [twoLevel_classicalY, hconst]
      field_simp <;> ring
    _ ≤ cStar+4*cStar*eps := by
      apply (div_le_iff₀ (by positivity : 0 < 1+eps)).mpr
      have hsq := mul_nonneg hcp.le (sq_nonneg eps)
      have hlin := mul_nonneg hcp.le he.le
      nlinarith only [hsq,hlin]

/-- Finite-epsilon sharpness: an explicit positive two-level spectrum gets
arbitrarily close to cStar from above. No compactness theorem is assumed. -/
theorem sharpness_arbitrarily_close (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧
      cStar < normalizedWorst (twoLevelSpectrum eps) ∧
      normalizedWorst (twoLevelSpectrum eps) < cStar+delta := by
  have hcp : 0 < cStar := by unfold cStar; positivity
  let eps := min 1 (delta/(8*cStar))
  have he : 0 < eps := by dsimp [eps]; positivity
  have he1 : eps ≤ 1 := min_le_left _ _
  have hsmall : eps ≤ delta/(8*cStar) := min_le_right _ _
  have hprod : eps*(8*cStar) ≤ delta := (le_div_iff₀ (by positivity)).mp hsmall
  refine ⟨eps,he,he1,normalizedWorst_strict _ (twoLevelSpectrum_positive_ordered eps he he1),?_⟩
  have hupper := twoLevel_normalized_upper eps he he1
  nlinarith only [hupper,hprod,hdelta]

noncomputable def spectrumRatioSet : Set ℝ :=
  {r | ∃ lam : Fin 4 → ℝ, positiveOrderedSpectrum lam ∧ r=normalizedWorst lam}

theorem sharp_constant_isGLB : IsGLB spectrumRatioSet cStar := by
  constructor
  · rintro r ⟨lam,hlam,rfl⟩
    exact (normalizedWorst_strict lam hlam).le
  · intro z hz
    by_contra hnot
    have hcz : cStar < z := lt_of_not_ge hnot
    obtain ⟨eps,he,he1,hlo,hhi⟩ := sharpness_arbitrarily_close (z-cStar) (sub_pos.mpr hcz)
    have hzle := hz (show normalizedWorst (twoLevelSpectrum eps) ∈ spectrumRatioSet from
      ⟨twoLevelSpectrum eps,twoLevelSpectrum_positive_ordered eps he he1,rfl⟩)
    linarith

theorem sharp_constant_sInf : sInf spectrumRatioSet = cStar := by
  apply sharp_constant_isGLB.csInf_eq
  exact ⟨normalizedWorst (twoLevelSpectrum 1), twoLevelSpectrum 1,
    twoLevelSpectrum_positive_ordered 1 (by norm_num) (by norm_num), rfl⟩

#print axioms sharpness_arbitrarily_close
#print axioms sharp_constant_isGLB
#print axioms sharp_constant_sInf

/-- Explicit epsilon-delta formulation of the two-level sharpness limit. -/
theorem twoLevel_ratio_limit (delta : ℝ) (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, 0 < eps → eps < eta →
      |normalizedWorst (twoLevelSpectrum eps)-cStar| < delta := by
  have hcp : 0 < cStar := by unfold cStar; positivity
  let eta := min 1 (delta/(4*cStar))
  have heta : 0 < eta := by dsimp [eta]; positivity
  refine ⟨eta,heta,?_⟩
  intro eps he hesmall
  have he1 : eps ≤ 1 := le_trans hesmall.le (min_le_left _ _)
  have hsmall : eps < delta/(4*cStar) := lt_of_lt_of_le hesmall (min_le_right _ _)
  have hprod : eps*(4*cStar) < delta := (lt_div_iff₀ (by positivity)).mp hsmall
  have hlo := normalizedWorst_strict _ (twoLevelSpectrum_positive_ordered eps he he1)
  have hhi := twoLevel_normalized_upper eps he he1
  rw [abs_of_pos (sub_pos.mpr hlo)]
  nlinarith only [hhi,hprod]

#print axioms twoLevel_ratio_limit

end PriceOfChoosingTwo
