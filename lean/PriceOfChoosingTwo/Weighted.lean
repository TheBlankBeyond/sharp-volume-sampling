import PriceOfChoosingTwo.Core

/-!
Alternative polynomial proof of the frozen weighted complementary-products
bound. This changes the proof route, not the theorem's scope. The three
nonnegative product roots are explicit hypotheses; no projector/minimax
theorem or completeness of a real Pluecker reduction is assumed or proved.
-/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 1000000

theorem product_root_bounds (M m A : ℝ)
    (hm : 0 ≤ m) (hMm : m ≤ M) (hA : 0 ≤ A) (hsq : A ^ 2 = M * m) :
    m ≤ A ∧ 2 * A ≤ M + m := by
  have hM : 0 ≤ M := le_trans hm hMm
  have hsmall : m ≤ A := by
    by_contra hh
    have hh' : A < m := lt_of_not_ge hh
    have hprod : 0 < (m - A) * (m + A) :=
      mul_pos (sub_pos.mpr hh') (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hMm) hm]
  have hsum : 2 * A ≤ M + m :=
    two_mul_le_add_of_sq_le_mul hM hm hsq.le
  exact ⟨hsmall, hsum⟩

theorem weighted_pair_cost_bounds (u w H M m A : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huw : w < 2 * u)
    (hm : 0 ≤ m) (hMm : m ≤ M) (hA : 0 ≤ A) (hsq : A ^ 2 = M * m)
    (hcost : u * M + (w - u) * m ≤ H) :
    w * A ≤ H ∧ u * (M + m) ≤ H + (2 * u - w) * A := by
  obtain ⟨hma, hasum⟩ := product_root_bounds M m A hm hMm hA hsq
  have hgap : 0 ≤ 2 * u - w := by linarith
  constructor
  · have h1 := mul_nonneg hu.le (sub_nonneg.mpr hasum)
    have h2 := mul_nonneg hgap (sub_nonneg.mpr hma)
    nlinarith
  · have h2 := mul_nonneg hgap (sub_nonneg.mpr hma)
    nlinarith

theorem weighted_complementary_bound
    (u w H M1 m1 M2 m2 M3 m3 A1 A2 A3 : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huw : w < 2 * u)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hsq1 : A1 ^ 2 = M1 * m1) (hsq2 : A2 ^ 2 = M2 * m2)
    (hsq3 : A3 ^ 2 = M3 * m3) (hroot : A3 = A1 + A2)
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : u * M1 + (w - u) * m1 ≤ H)
    (hcost2 : u * M2 + (w - u) * m2 ≤ H)
    (hcost3 : u * M3 + (w - u) * m3 ≤ H) :
    u * w / (4 * u + w) ≤ H := by
  obtain ⟨ha1, ht1⟩ := weighted_pair_cost_bounds u w H M1 m1 A1
    hu hw huw hm1 hMm1 hA1 hsq1 hcost1
  obtain ⟨ha2, ht2⟩ := weighted_pair_cost_bounds u w H M2 m2 A2
    hu hw huw hm2 hMm2 hA2 hsq2 hcost2
  obtain ⟨ha3, ht3⟩ := weighted_pair_cost_bounds u w H M3 m3 A3
    hu hw huw hm3 hMm3 hA3 hsq3 hcost3
  have htotal : u ≤ 3 * H + 2 * (2 * u - w) * A3 := by
    nlinarith
  have hmult := mul_le_mul_of_nonneg_right htotal hw.le
  have hcomp := mul_le_mul_of_nonneg_left ha3
    (show 0 ≤ 2 * (2 * u - w) by linarith)
  have hpoly : u * w ≤ (4 * u + w) * H := by nlinarith
  apply (div_le_iff₀ (show 0 < 4 * u + w by linarith)).mpr
  nlinarith

#print axioms product_root_bounds
#print axioms weighted_pair_cost_bounds
#print axioms weighted_complementary_bound

/-- Equality in the weighted bound has two balanced complementary pairs and
one zero smaller coordinate. Since A3 is the sum root, pair 3 is balanced. -/
theorem weighted_complementary_equality_structure
    (u w H M1 m1 M2 m2 M3 m3 A1 A2 A3 : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huw : w < 2 * u)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hsq1 : A1 ^ 2 = M1 * m1) (hsq2 : A2 ^ 2 = M2 * m2)
    (hsq3 : A3 ^ 2 = M3 * m3) (hroot : A3 = A1 + A2)
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : u * M1 + (w - u) * m1 ≤ H)
    (hcost2 : u * M2 + (w - u) * m2 ≤ H)
    (hcost3 : u * M3 + (w - u) * m3 ≤ H)
    (hsat : u * w = (4 * u + w) * H) :
    m1 = A1 ∧ m2 = A2 ∧ m3 = A3 ∧ w * A3 = H ∧
    ((m1 = 0 ∧ M2 = m2 ∧ M3 = m3) ∨
     (m2 = 0 ∧ M1 = m1 ∧ M3 = m3)) := by
  have hc : 0 < 2 * u - w := by linarith
  obtain ⟨ha1, ht1⟩ := weighted_pair_cost_bounds u w H M1 m1 A1
    hu hw huw hm1 hMm1 hA1 hsq1 hcost1
  obtain ⟨ha2, ht2⟩ := weighted_pair_cost_bounds u w H M2 m2 A2
    hu hw huw hm2 hMm2 hA2 hsq2 hcost2
  obtain ⟨ha3, ht3⟩ := weighted_pair_cost_bounds u w H M3 m3 A3
    hu hw huw hm3 hMm3 hA3 hsq3 hcost3
  have hnormu : u * (M1 + m1 + M2 + m2 + M3 + m3) = u := by rw [hnorm]; ring
  have hrootu : (2 * u - w) * (A1 + A2 + A3) = 2 * (2 * u - w) * A3 := by
    rw [hroot]; ring
  have htotal : u ≤ 3 * H + 2 * (2 * u - w) * A3 := by
    nlinarith only [ht1, ht2, ht3, hrootu, hnormu]
  have hmult := mul_le_mul_of_nonneg_right htotal hw.le
  have hmul : (2 * (2 * u - w)) * H ≤
      (2 * (2 * u - w)) * (w * A3) := by nlinarith only [hmult, hsat]
  have hwa : w * A3 = H := le_antisymm ha3
    ((mul_le_mul_iff_right₀ (show 0 < 2 * (2 * u - w) by positivity)).mp hmul)
  have hac : (2 * u - w) * (w * A3) = (2 * u - w) * H := by rw [hwa]
  have hsum_mul : w * u = w * (3 * H + 2 * (2 * u - w) * A3) := by
    nlinarith only [hsat, hac]
  have hsum : u = 3 * H + 2 * (2 * u - w) * A3 :=
    mul_left_cancel₀ (ne_of_gt hw) hsum_mul
  have he1 : u * (M1 + m1) = H + (2 * u - w) * A1 := by
    nlinarith only [ht1, ht2, ht3, hsum, hrootu, hnormu]
  have he2 : u * (M2 + m2) = H + (2 * u - w) * A2 := by
    nlinarith only [ht1, ht2, ht3, hsum, hrootu, hnormu]
  have he3 : u * (M3 + m3) = H + (2 * u - w) * A3 := by
    nlinarith only [ht1, ht2, ht3, hsum, hrootu, hnormu]
  have helper (M m A : ℝ) (hm : 0 ≤ m) (hMm : m ≤ M)
      (hA : 0 ≤ A) (hsq : A ^ 2 = M * m)
      (hcost : u * M + (w - u) * m ≤ H)
      (he : u * (M + m) = H + (2 * u - w) * A) : m = A := by
    have hma := (product_root_bounds M m A hm hMm hA hsq).1
    have hmprod : (2 * u - w) * A ≤ (2 * u - w) * m := by
      nlinarith only [he, hcost]
    exact le_antisymm hma ((mul_le_mul_iff_right₀ hc).mp hmprod)
  have hmA1 := helper M1 m1 A1 hm1 hMm1 hA1 hsq1 hcost1 he1
  have hmA2 := helper M2 m2 A2 hm2 hMm2 hA2 hsq2 hcost2 he2
  have hmA3 := helper M3 m3 A3 hm3 hMm3 hA3 hsq3 hcost3 he3
  have hc1 : u * M1 + (w - u) * A1 = H := by
    rw [← hmA1] at he1 ⊢
    nlinarith only [he1]
  have hc2 : u * M2 + (w - u) * A2 = H := by
    rw [← hmA2] at he2 ⊢
    nlinarith only [he2]
  have hH : 0 < H := by
    have hp := mul_pos hu hw
    have hd : 0 < 4 * u + w := by linarith
    by_contra hh
    have hz : H ≤ 0 := le_of_not_gt hh
    nlinarith only [hp, hsat, mul_nonpos_of_nonneg_of_nonpos hd.le hz]
  have hA3p : 0 < A3 := by
    have hp : 0 < w * A3 := by rw [hwa]; exact hH
    by_contra hh
    have hz : A3 ≤ 0 := le_of_not_gt hh
    have hn := mul_nonpos_of_nonneg_of_nonpos hw.le hz
    linarith only [hp, hn]
  have balance (M A : ℝ) (hsq : A ^ 2 = M * A) (hpos : A ≠ 0) : M = A := by
    have hz : (M - A) * A = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with hh | hh
    · linarith
    · exact False.elim (hpos hh)
  have hb3 : M3 = m3 := by
    rw [hmA3]
    apply balance M3 A3
    · simpa [hmA3] using hsq3
    · exact ne_of_gt hA3p
  refine ⟨hmA1, hmA2, hmA3, hwa, ?_⟩
  by_cases hz1 : A1 = 0
  · have hp2 : 0 < A2 := by linarith
    left
    refine ⟨by simpa [hmA1] using hz1, ?_, hb3⟩
    rw [hmA2]
    exact balance M2 A2 (by simpa [hmA2] using hsq2) (ne_of_gt hp2)
  · have hb1 : M1 = A1 := balance M1 A1 (by simpa [hmA1] using hsq1) hz1
    have hw1 : w * A1 = H := by
      rw [hb1] at hc1
      nlinarith only [hc1]
    have hwr : w * A3 = w * A1 + w * A2 := by rw [hroot]; ring
    have hzprod : w * A2 = 0 := by linarith only [hwr, hwa, hw1]
    have hz2 : A2 = 0 := (mul_eq_zero.mp hzprod).resolve_left (ne_of_gt hw)
    right
    exact ⟨by simpa [hmA2] using hz2, by simpa [hmA1] using hb1, hb3⟩

#print axioms weighted_complementary_equality_structure

/-- The frozen statement with actual nonnegative square roots, rather than
auxiliary variables carrying squared-product equations. -/
theorem weighted_complementary_sqrt_bound
    (u w H M1 m1 M2 m2 M3 m3 : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huw : w < 2 * u)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hroot : Real.sqrt (M3 * m3) = Real.sqrt (M1 * m1) + Real.sqrt (M2 * m2))
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : u * M1 + (w - u) * m1 ≤ H)
    (hcost2 : u * M2 + (w - u) * m2 ≤ H)
    (hcost3 : u * M3 + (w - u) * m3 ≤ H) :
    u * w / (4 * u + w) ≤ H := by
  exact weighted_complementary_bound u w H M1 m1 M2 m2 M3 m3
    (Real.sqrt (M1 * m1)) (Real.sqrt (M2 * m2)) (Real.sqrt (M3 * m3))
    hu hw huw hm1 hm2 hm3 hMm1 hMm2 hMm3
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (mul_nonneg (le_trans hm1 hMm1) hm1))
    (Real.sq_sqrt (mul_nonneg (le_trans hm2 hMm2) hm2))
    (Real.sq_sqrt (mul_nonneg (le_trans hm3 hMm3) hm3))
    hroot hnorm hcost1 hcost2 hcost3

/-- Normalization and saturation of the stated canonical equality pattern:
one pair (eta,0), and two pairs (z,z). -/
theorem weighted_canonical_attainment (u w : ℝ) (hu : 0 < u) (hw : 0 < w) :
    let z := u / (4 * u + w)
    let eta := w / (4 * u + w)
    eta + 4 * z = 1 ∧
    u * eta = u * w / (4 * u + w) ∧
    u * z + (w - u) * z = u * w / (4 * u + w) := by
  dsimp
  have hd : 4 * u + w ≠ 0 := ne_of_gt (by linarith : 0 < 4 * u + w)
  constructor
  · field_simp [hd] <;> ring
  · constructor <;> field_simp [hd] <;> ring

#print axioms weighted_complementary_sqrt_bound
#print axioms weighted_canonical_attainment

end PriceOfChoosingTwo
