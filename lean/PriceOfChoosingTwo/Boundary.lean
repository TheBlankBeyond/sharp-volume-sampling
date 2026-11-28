import PriceOfChoosingTwo.Weighted
import Mathlib.Tactic.Push
import PriceOfChoosingTwo.OriginalDefinitions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Real six-minor boundary theorem. The normalization and signed Pluecker
equation are the only geometric hypotheses in the six-minor result below.
The matrix-to-minor bridge is deliberately a separate module. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 1000000

theorem real_plucker_absolute_cases (x y z : ℝ) (h : x - y + z = 0) :
    |x| = |y| + |z| ∨ |y| = |x| + |z| ∨ |z| = |x| + |y| := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, hz] <;>
    first | left; linarith | right; left; linarith | right; right; linarith

theorem complementary_product_root (a b : ℝ) :
    |a * b| ^ 2 = max (a ^ 2) (b ^ 2) * min (a ^ 2) (b ^ 2) := by
  rw [sq_abs]
  rcases le_total (a ^ 2) (b ^ 2) with hh | hh
  · rw [max_eq_right hh, min_eq_left hh]; ring
  · rw [max_eq_left hh, min_eq_right hh]; ring

theorem weighted_complementary_any_root_bound
    (u w H M1 m1 M2 m2 M3 m3 A1 A2 A3 : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huw : w < 2 * u)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hsq1 : A1 ^ 2 = M1 * m1) (hsq2 : A2 ^ 2 = M2 * m2)
    (hsq3 : A3 ^ 2 = M3 * m3)
    (hroot : A1 = A2 + A3 ∨ A2 = A1 + A3 ∨ A3 = A1 + A2)
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : u * M1 + (w - u) * m1 ≤ H)
    (hcost2 : u * M2 + (w - u) * m2 ≤ H)
    (hcost3 : u * M3 + (w - u) * m3 ≤ H) :
    u * w / (4 * u + w) ≤ H := by
  rcases hroot with hh | hh | hh
  · exact weighted_complementary_bound u w H M2 m2 M3 m3 M1 m1 A2 A3 A1
      hu hw huw hm2 hm3 hm1 hMm2 hMm3 hMm1 hA2 hA3 hA1 hsq2 hsq3 hsq1
      hh (by linarith) hcost2 hcost3 hcost1
  · exact weighted_complementary_bound u w H M1 m1 M3 m3 M2 m2 A1 A3 A2
      hu hw huw hm1 hm3 hm2 hMm1 hMm3 hMm2 hA1 hA3 hA2 hsq1 hsq3 hsq2
      hh (by linarith) hcost1 hcost3 hcost2
  · exact weighted_complementary_bound u w H M1 m1 M2 m2 M3 m3 A1 A2 A3
      hu hw huw hm1 hm2 hm3 hMm1 hMm2 hMm3 hA1 hA2 hA3 hsq1 hsq2 hsq3
      hh hnorm hcost1 hcost2 hcost3

theorem boundary_weight_constants :
    0 < gamma - 1 ∧ 0 < gamma ∧ gamma < 2 * (gamma - 1) ∧
    (gamma - 1) * gamma / (4 * (gamma - 1) + gamma) = 1 := by
  have hs := sqrt5_sq
  have hp := Real.sqrt_nonneg (5 : ℝ)
  unfold gamma
  constructor
  · linarith
  constructor
  · positivity
  constructor
  · nlinarith
  · apply (div_eq_one_iff_eq (ne_of_gt (by linarith :
        0 < 4 * (3 + Real.sqrt 5 - 1) + (3 + Real.sqrt 5)))).mpr
    nlinarith

/-- The larger squared minor in any complementary pair with saturated
weighted cost gives a finite boundary payoff at most gamma. -/
theorem boundary_pair_from_cost (a b : ℝ)
    (hh : 1 ≤ (gamma - 1) * max (a ^ 2) (b ^ 2) + min (a ^ 2) (b ^ 2)) :
    (0 < a ^ 2 ∧ (1 + a ^ 2 - b ^ 2) / a ^ 2 ≤ gamma) ∨
    (0 < b ^ 2 ∧ (1 + b ^ 2 - a ^ 2) / b ^ 2 ≤ gamma) := by
  have hg := boundary_weight_constants
  rcases le_total (a ^ 2) (b ^ 2) with hab | hab
  · rw [max_eq_right hab, min_eq_left hab] at hh
    right
    have hb : 0 < b ^ 2 := by
      by_contra hn
      have hb0 : b ^ 2 = 0 := le_antisymm (le_of_not_gt hn) (sq_nonneg b)
      rw [hb0] at hh hab
      nlinarith [sq_nonneg a]
    refine ⟨hb, (div_le_iff₀ hb).mpr ?_⟩
    nlinarith
  · rw [max_eq_left hab, min_eq_right hab] at hh
    left
    have ha : 0 < a ^ 2 := by
      by_contra hn
      have ha0 : a ^ 2 = 0 := le_antisymm (le_of_not_gt hn) (sq_nonneg a)
      rw [ha0] at hh hab
      nlinarith [sq_nonneg b]
    refine ⟨ha, (div_le_iff₀ ha).mpr ?_⟩
    nlinarith

/-- A real normalized decomposable two-vector has a positive squared minor
whose complementary block payoff is at most the sharp constant. There is no
nonzero-minor hypothesis: nonemptiness is part of the conclusion. -/
theorem real_six_minor_boundary
    (a b c d e f : ℝ)
    (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 1)
    (hplucker : a * f - b * e + c * d = 0) :
    (0 < a ^ 2 ∧ (1 + a ^ 2 - f ^ 2) / a ^ 2 ≤ gamma) ∨
    (0 < f ^ 2 ∧ (1 + f ^ 2 - a ^ 2) / f ^ 2 ≤ gamma) ∨
    (0 < b ^ 2 ∧ (1 + b ^ 2 - e ^ 2) / b ^ 2 ≤ gamma) ∨
    (0 < e ^ 2 ∧ (1 + e ^ 2 - b ^ 2) / e ^ 2 ≤ gamma) ∨
    (0 < c ^ 2 ∧ (1 + c ^ 2 - d ^ 2) / c ^ 2 ≤ gamma) ∨
    (0 < d ^ 2 ∧ (1 + d ^ 2 - c ^ 2) / d ^ 2 ≤ gamma) := by
  let M1 := max (a ^ 2) (f ^ 2)
  let m1 := min (a ^ 2) (f ^ 2)
  let M2 := max (b ^ 2) (e ^ 2)
  let m2 := min (b ^ 2) (e ^ 2)
  let M3 := max (c ^ 2) (d ^ 2)
  let m3 := min (c ^ 2) (d ^ 2)
  let C1 := (gamma - 1) * M1 + m1
  let C2 := (gamma - 1) * M2 + m2
  let C3 := (gamma - 1) * M3 + m3
  let H := max C1 (max C2 C3)
  have hm1 : 0 ≤ m1 := le_min (sq_nonneg _) (sq_nonneg _)
  have hm2 : 0 ≤ m2 := le_min (sq_nonneg _) (sq_nonneg _)
  have hm3 : 0 ≤ m3 := le_min (sq_nonneg _) (sq_nonneg _)
  have hp1 : m1 ≤ M1 := le_trans (min_le_left _ _) (le_max_left _ _)
  have hp2 : m2 ≤ M2 := le_trans (min_le_left _ _) (le_max_left _ _)
  have hp3 : m3 ≤ M3 := le_trans (min_le_left _ _) (le_max_left _ _)
  have hsum : M1 + m1 + M2 + m2 + M3 + m3 = 1 := by
    have h1 := max_add_min (a ^ 2) (f ^ 2)
    have h2 := max_add_min (b ^ 2) (e ^ 2)
    have h3 := max_add_min (c ^ 2) (d ^ 2)
    dsimp [M1, m1, M2, m2, M3, m3]
    linarith
  obtain ⟨hu, hw, huw, hvalue⟩ := boundary_weight_constants
  have hc1 : (gamma - 1) * M1 + (gamma - (gamma - 1)) * m1 ≤ H := by
    have hh : C1 ≤ H := le_max_left _ _
    dsimp [C1] at hh
    nlinarith only [hh]
  have hc2 : (gamma - 1) * M2 + (gamma - (gamma - 1)) * m2 ≤ H := by
    have hh : C2 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [C2] at hh
    nlinarith only [hh]
  have hc3 : (gamma - 1) * M3 + (gamma - (gamma - 1)) * m3 ≤ H := by
    have hh : C3 ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp [C3] at hh
    nlinarith only [hh]
  have hh := weighted_complementary_any_root_bound
    (gamma - 1) gamma H M1 m1 M2 m2 M3 m3 |a * f| |b * e| |c * d|
    hu hw huw hm1 hm2 hm3 hp1 hp2 hp3
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (complementary_product_root a f) (complementary_product_root b e)
    (complementary_product_root c d)
    (real_plucker_absolute_cases _ _ _ hplucker) hsum hc1 hc2 hc3
  rw [hvalue] at hh
  rcases le_max_iff.mp hh with hh | hh
  · rcases boundary_pair_from_cost a f hh with ha | hf
    · exact Or.inl ha
    · exact Or.inr (Or.inl hf)
  · rcases le_max_iff.mp hh with hh | hh
    · rcases boundary_pair_from_cost b e hh with hb | he
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · rcases boundary_pair_from_cost c d hh with hc | hd
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hd))))

noncomputable def boundaryZ : ℝ := (3 - Real.sqrt 5) / 4
noncomputable def boundaryEta : ℝ := Real.sqrt 5 - 2

theorem boundary_equality_constants :
    0 < boundaryZ ∧ 0 < boundaryEta ∧
    gamma * boundaryZ = 1 ∧ (gamma - 1) * boundaryEta = 1 ∧
    boundaryEta + 4 * boundaryZ = 1 := by
  have hs := sqrt5_sq
  have hp := Real.sqrt_nonneg (5 : ℝ)
  unfold gamma boundaryZ boundaryEta
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

def BoundaryBalanced (M m : ℝ) : Prop := M = boundaryZ ∧ m = boundaryZ
def BoundaryExceptional (M m : ℝ) : Prop := M = boundaryEta ∧ m = 0

/-- The complete pattern of the sorted complementary squared-minor pairs.
This asserts a squared-minor pattern, not a signed-coordinate orbit. -/
def BoundarySortedPattern (M1 m1 M2 m2 M3 m3 : ℝ) : Prop :=
    (BoundaryExceptional M1 m1 ∧ BoundaryBalanced M2 m2 ∧ BoundaryBalanced M3 m3) ∨
    (BoundaryBalanced M1 m1 ∧ BoundaryExceptional M2 m2 ∧ BoundaryBalanced M3 m3) ∨
    (BoundaryBalanced M1 m1 ∧ BoundaryBalanced M2 m2 ∧ BoundaryExceptional M3 m3)

theorem boundary_pair_cost_cap (a b : ℝ)
    (ha : 0 < a ^ 2 → gamma ≤ (1 + a ^ 2 - b ^ 2) / a ^ 2)
    (hb : 0 < b ^ 2 → gamma ≤ (1 + b ^ 2 - a ^ 2) / b ^ 2) :
    (gamma - 1) * max (a ^ 2) (b ^ 2) + min (a ^ 2) (b ^ 2) ≤ 1 := by
  rcases le_total (a ^ 2) (b ^ 2) with hab | hab
  · rw [max_eq_right hab, min_eq_left hab]
    by_cases hp : 0 < b ^ 2
    · have hh := (le_div_iff₀ hp).mp (hb hp)
      nlinarith
    · have hz : b ^ 2 = 0 := le_antisymm (le_of_not_gt hp) (sq_nonneg _)
      rw [hz] at hab ⊢
      nlinarith [sq_nonneg a]
  · rw [max_eq_left hab, min_eq_right hab]
    by_cases hp : 0 < a ^ 2
    · have hh := (le_div_iff₀ hp).mp (ha hp)
      nlinarith
    · have hz : a ^ 2 = 0 := le_antisymm (le_of_not_gt hp) (sq_nonneg _)
      rw [hz] at hab ⊢
      nlinarith [sq_nonneg b]

theorem boundary_equality_sum_root
    (M1 m1 M2 m2 M3 m3 A1 A2 A3 : ℝ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hsq1 : A1 ^ 2 = M1 * m1) (hsq2 : A2 ^ 2 = M2 * m2)
    (hsq3 : A3 ^ 2 = M3 * m3) (hroot : A3 = A1 + A2)
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : (gamma - 1) * M1 + m1 ≤ 1)
    (hcost2 : (gamma - 1) * M2 + m2 ≤ 1)
    (hcost3 : (gamma - 1) * M3 + m3 ≤ 1) :
    (BoundaryExceptional M1 m1 ∧ BoundaryBalanced M2 m2 ∧ BoundaryBalanced M3 m3) ∨
    (BoundaryBalanced M1 m1 ∧ BoundaryExceptional M2 m2 ∧ BoundaryBalanced M3 m3) := by
  obtain ⟨hu, hw, huw, _⟩ := boundary_weight_constants
  obtain ⟨hz, he, hgz, hae, hnormze⟩ := boundary_equality_constants
  have hsat : (gamma - 1) * gamma = (4 * (gamma - 1) + gamma) * 1 := by
    unfold gamma
    nlinarith [sqrt5_sq]
  obtain ⟨hmA1, hmA2, hmA3, hwa, hcase⟩ :=
    weighted_complementary_equality_structure (gamma - 1) gamma 1
      M1 m1 M2 m2 M3 m3 A1 A2 A3 hu hw huw
      hm1 hm2 hm3 hMm1 hMm2 hMm3 hA1 hA2 hA3 hsq1 hsq2 hsq3 hroot hnorm
      (by nlinarith only [hcost1]) (by nlinarith only [hcost2])
      (by nlinarith only [hcost3]) hsat
  have hA3z : A3 = boundaryZ := by nlinarith only [hwa, hgz, hw]
  rcases hcase with ⟨hzero, hb2, hb3⟩ | ⟨hzero, hb1, hb3⟩
  · have hA1z : A1 = 0 := by linarith only [hmA1, hzero]
    have hA2z : A2 = boundaryZ := by linarith only [hroot, hA1z, hA3z]
    have hb2z : BoundaryBalanced M2 m2 := by
      constructor <;> linarith only [hb2, hmA2, hA2z]
    have hb3z : BoundaryBalanced M3 m3 := by
      constructor <;> linarith only [hb3, hmA3, hA3z]
    left
    refine ⟨⟨?_, hzero⟩, hb2z, hb3z⟩
    obtain ⟨hM2, hm2⟩ := hb2z
    obtain ⟨hM3, hm3⟩ := hb3z
    linarith only [hnorm, hzero, hM2, hm2, hM3, hm3, hnormze]
  · have hA2z : A2 = 0 := by linarith only [hmA2, hzero]
    have hA1z : A1 = boundaryZ := by linarith only [hroot, hA2z, hA3z]
    have hb1z : BoundaryBalanced M1 m1 := by
      constructor <;> linarith only [hb1, hmA1, hA1z]
    have hb3z : BoundaryBalanced M3 m3 := by
      constructor <;> linarith only [hb3, hmA3, hA3z]
    right
    refine ⟨hb1z, ⟨?_, hzero⟩, hb3z⟩
    obtain ⟨hM1, hm1⟩ := hb1z
    obtain ⟨hM3, hm3⟩ := hb3z
    linarith only [hnorm, hzero, hM1, hm1, hM3, hm3, hnormze]

theorem boundary_equality_any_root
    (M1 m1 M2 m2 M3 m3 A1 A2 A3 : ℝ)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (hMm1 : m1 ≤ M1) (hMm2 : m2 ≤ M2) (hMm3 : m3 ≤ M3)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hsq1 : A1 ^ 2 = M1 * m1) (hsq2 : A2 ^ 2 = M2 * m2)
    (hsq3 : A3 ^ 2 = M3 * m3)
    (hroot : A1 = A2 + A3 ∨ A2 = A1 + A3 ∨ A3 = A1 + A2)
    (hnorm : M1 + m1 + M2 + m2 + M3 + m3 = 1)
    (hcost1 : (gamma - 1) * M1 + m1 ≤ 1)
    (hcost2 : (gamma - 1) * M2 + m2 ≤ 1)
    (hcost3 : (gamma - 1) * M3 + m3 ≤ 1) :
    BoundarySortedPattern M1 m1 M2 m2 M3 m3 := by
  rcases hroot with hh | hh | hh
  · have hp := boundary_equality_sum_root M2 m2 M3 m3 M1 m1 A2 A3 A1
      hm2 hm3 hm1 hMm2 hMm3 hMm1 hA2 hA3 hA1 hsq2 hsq3 hsq1
      hh (by linarith) hcost2 hcost3 hcost1
    rcases hp with ⟨he2, hb3, hb1⟩ | ⟨hb2, he3, hb1⟩
    · exact Or.inr (Or.inl ⟨hb1, he2, hb3⟩)
    · exact Or.inr (Or.inr ⟨hb1, hb2, he3⟩)
  · have hp := boundary_equality_sum_root M1 m1 M3 m3 M2 m2 A1 A3 A2
      hm1 hm3 hm2 hMm1 hMm3 hMm2 hA1 hA3 hA2 hsq1 hsq3 hsq2
      hh (by linarith) hcost1 hcost3 hcost2
    rcases hp with ⟨he1, hb3, hb2⟩ | ⟨hb1, he3, hb2⟩
    · exact Or.inl ⟨he1, hb2, hb3⟩
    · exact Or.inr (Or.inr ⟨hb1, hb2, he3⟩)
  · have hp := boundary_equality_sum_root M1 m1 M2 m2 M3 m3 A1 A2 A3
      hm1 hm2 hm3 hMm1 hMm2 hMm3 hA1 hA2 hA3 hsq1 hsq2 hsq3
      hh hnorm hcost1 hcost2 hcost3
    rcases hp with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)

/-- Necessity of the squared-minor equality pattern, with all positive
minor payoffs bounded below by gamma. Singular minors impose no condition. -/
theorem real_six_minor_boundary_equality
    (a b c d e f : ℝ)
    (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 1)
    (hplucker : a * f - b * e + c * d = 0)
    (ha : 0 < a ^ 2 → gamma ≤ (1 + a ^ 2 - f ^ 2) / a ^ 2)
    (hf : 0 < f ^ 2 → gamma ≤ (1 + f ^ 2 - a ^ 2) / f ^ 2)
    (hb : 0 < b ^ 2 → gamma ≤ (1 + b ^ 2 - e ^ 2) / b ^ 2)
    (he : 0 < e ^ 2 → gamma ≤ (1 + e ^ 2 - b ^ 2) / e ^ 2)
    (hc : 0 < c ^ 2 → gamma ≤ (1 + c ^ 2 - d ^ 2) / c ^ 2)
    (hd : 0 < d ^ 2 → gamma ≤ (1 + d ^ 2 - c ^ 2) / d ^ 2) :
    BoundarySortedPattern
      (max (a ^ 2) (f ^ 2)) (min (a ^ 2) (f ^ 2))
      (max (b ^ 2) (e ^ 2)) (min (b ^ 2) (e ^ 2))
      (max (c ^ 2) (d ^ 2)) (min (c ^ 2) (d ^ 2)) := by
  apply boundary_equality_any_root _ _ _ _ _ _ |a * f| |b * e| |c * d|
  · exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact le_min (sq_nonneg _) (sq_nonneg _)
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact abs_nonneg _
  · exact abs_nonneg _
  · exact abs_nonneg _
  · exact complementary_product_root _ _
  · exact complementary_product_root _ _
  · exact complementary_product_root _ _
  · exact real_plucker_absolute_cases _ _ _ hplucker
  · have h1 := max_add_min (a ^ 2) (f ^ 2)
    have h2 := max_add_min (b ^ 2) (e ^ 2)
    have h3 := max_add_min (c ^ 2) (d ^ 2)
    linarith
  · exact boundary_pair_cost_cap _ _ ha hf
  · exact boundary_pair_cost_cap _ _ hb he
  · exact boundary_pair_cost_cap _ _ hc hd

theorem boundary_canonical_payoffs :
    (1 + boundaryZ - boundaryZ) / boundaryZ = gamma ∧
    (1 + boundaryEta - 0) / boundaryEta = gamma := by
  obtain ⟨hz, he, hgz, hae, _⟩ := boundary_equality_constants
  constructor
  · apply (div_eq_iff (ne_of_gt hz)).mpr
    nlinarith only [hgz]
  · apply (div_eq_iff (ne_of_gt he)).mpr
    nlinarith only [hae]

/-- A signed normalized decomposable two-vector with the canonical six
squared minors. Its five nonzero-coordinate payoffs are the two expressions
in boundary_canonical_payoffs. -/
theorem boundary_canonical_signed_minors :
    let r := Real.sqrt boundaryZ
    let s := Real.sqrt boundaryEta
    r ^ 2 + 0 ^ 2 + r ^ 2 + (-r) ^ 2 + s ^ 2 + r ^ 2 = 1 ∧
    r * r - 0 * s + r * (-r) = 0 ∧
    (r ^ 2, (0 : ℝ) ^ 2, r ^ 2, (-r) ^ 2, s ^ 2, r ^ 2) =
      (boundaryZ, 0, boundaryZ, boundaryZ, boundaryEta, boundaryZ) := by
  obtain ⟨hz, he, _, _, hnorm⟩ := boundary_equality_constants
  have hr := Real.sq_sqrt hz.le
  have hs := Real.sq_sqrt he.le
  dsimp
  constructor
  · nlinarith only [hr, hs, hnorm]
  constructor
  · ring
  · simp only [neg_sq, hr, hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]

theorem boundary_pair_lower_from_cost_cap (a b : ℝ)
    (hcap : (gamma - 1) * max (a ^ 2) (b ^ 2) + min (a ^ 2) (b ^ 2) ≤ 1) :
    (0 < a ^ 2 → gamma ≤ (1 + a ^ 2 - b ^ 2) / a ^ 2) ∧
    (0 < b ^ 2 → gamma ≤ (1 + b ^ 2 - a ^ 2) / b ^ 2) := by
  have hg : 0 ≤ gamma - 2 := by
    unfold gamma
    have hh := Real.sqrt_nonneg (5 : ℝ)
    linarith
  rcases le_total (a ^ 2) (b ^ 2) with hab | hab
  · rw [max_eq_right hab, min_eq_left hab] at hcap
    have hprod := mul_nonneg hg (sub_nonneg.mpr hab)
    constructor
    · intro ha
      apply (le_div_iff₀ ha).mpr
      nlinarith
    · intro hb
      apply (le_div_iff₀ hb).mpr
      nlinarith
  · rw [max_eq_left hab, min_eq_right hab] at hcap
    have hprod := mul_nonneg hg (sub_nonneg.mpr hab)
    constructor
    · intro ha
      apply (le_div_iff₀ ha).mpr
      nlinarith
    · intro hb
      apply (le_div_iff₀ hb).mpr
      nlinarith

theorem boundary_pattern_pair_cost (M m : ℝ)
    (hh : BoundaryBalanced M m ∨ BoundaryExceptional M m) :
    (gamma - 1) * M + m = 1 := by
  obtain ⟨_, _, hgz, hae, _⟩ := boundary_equality_constants
  rcases hh with ⟨hM, hm⟩ | ⟨hM, hm⟩
  · rw [hM, hm]
    nlinarith only [hgz]
  · rw [hM, hm]
    nlinarith only [hae]

theorem boundary_sorted_pattern_cost_caps (M1 m1 M2 m2 M3 m3 : ℝ)
    (hp : BoundarySortedPattern M1 m1 M2 m2 M3 m3) :
    (gamma - 1) * M1 + m1 = 1 ∧
    (gamma - 1) * M2 + m2 = 1 ∧
    (gamma - 1) * M3 + m3 = 1 := by
  rcases hp with ⟨he1, hb2, hb3⟩ | ⟨hb1, he2, hb3⟩ | ⟨hb1, hb2, he3⟩
  · exact ⟨boundary_pattern_pair_cost _ _ (Or.inr he1),
      boundary_pattern_pair_cost _ _ (Or.inl hb2),
      boundary_pattern_pair_cost _ _ (Or.inl hb3)⟩
  · exact ⟨boundary_pattern_pair_cost _ _ (Or.inl hb1),
      boundary_pattern_pair_cost _ _ (Or.inr he2),
      boundary_pattern_pair_cost _ _ (Or.inl hb3)⟩
  · exact ⟨boundary_pattern_pair_cost _ _ (Or.inl hb1),
      boundary_pattern_pair_cost _ _ (Or.inl hb2),
      boundary_pattern_pair_cost _ _ (Or.inr he3)⟩

/-- Complete equality classification at the real six-minor level. The left
side is exactly the assertion that every finite block payoff is at least
gamma; the universal upper bound guarantees one is equal to gamma. -/
theorem real_six_minor_boundary_equality_iff
    (a b c d e f : ℝ)
    (hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 1)
    (hplucker : a * f - b * e + c * d = 0) :
    ((0 < a ^ 2 → gamma ≤ (1 + a ^ 2 - f ^ 2) / a ^ 2) ∧
     (0 < f ^ 2 → gamma ≤ (1 + f ^ 2 - a ^ 2) / f ^ 2) ∧
     (0 < b ^ 2 → gamma ≤ (1 + b ^ 2 - e ^ 2) / b ^ 2) ∧
     (0 < e ^ 2 → gamma ≤ (1 + e ^ 2 - b ^ 2) / e ^ 2) ∧
     (0 < c ^ 2 → gamma ≤ (1 + c ^ 2 - d ^ 2) / c ^ 2) ∧
     (0 < d ^ 2 → gamma ≤ (1 + d ^ 2 - c ^ 2) / d ^ 2)) ↔
    BoundarySortedPattern
      (max (a ^ 2) (f ^ 2)) (min (a ^ 2) (f ^ 2))
      (max (b ^ 2) (e ^ 2)) (min (b ^ 2) (e ^ 2))
      (max (c ^ 2) (d ^ 2)) (min (c ^ 2) (d ^ 2)) := by
  constructor
  · rintro ⟨ha, hf, hb, he, hc, hd⟩
    exact real_six_minor_boundary_equality a b c d e f hnorm hplucker ha hf hb he hc hd
  · intro hp
    obtain ⟨h1, h2, h3⟩ := boundary_sorted_pattern_cost_caps _ _ _ _ _ _ hp
    obtain ⟨ha, hf⟩ := boundary_pair_lower_from_cost_cap a f h1.le
    obtain ⟨hb, he⟩ := boundary_pair_lower_from_cost_cap b e h2.le
    obtain ⟨hc, hd⟩ := boundary_pair_lower_from_cost_cap c d h3.le
    exact ⟨ha, hf, hb, he, hc, hd⟩

abbrev BoundaryFrame := Matrix (Fin 4) (Fin 2) ℝ

def boundaryMinor (U : BoundaryFrame) (i : Fin 6) : ℝ :=
  U (pairEmbedding i 0) 0 * U (pairEmbedding i 1) 1 -
    U (pairEmbedding i 0) 1 * U (pairEmbedding i 1) 0

def boundaryProjector (U : BoundaryFrame) : Mat4 := U * U.transpose

def complementaryPair : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | _ => 0

theorem boundary_frame_column_identities (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2 + U 3 0 ^ 2 = 1 ∧
    U 0 1 ^ 2 + U 1 1 ^ 2 + U 2 1 ^ 2 + U 3 1 ^ 2 = 1 ∧
    U 0 0 * U 0 1 + U 1 0 * U 1 1 + U 2 0 * U 2 1 + U 3 0 * U 3 1 = 0 := by
  have h0 := congrArg (fun A => A 0 0) hU
  have h1 := congrArg (fun A => A 1 1) hU
  have h01 := congrArg (fun A => A 0 1) hU
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ] at h0 h1 h01
  change U 0 0 * U 0 0 + (U 1 0 * U 1 0 + (U 2 0 * U 2 0 + U 3 0 * U 3 0)) = 1 at h0
  change U 0 1 * U 0 1 + (U 1 1 * U 1 1 + (U 2 1 * U 2 1 + U 3 1 * U 3 1)) = 1 at h1
  change U 0 0 * U 0 1 + (U 1 0 * U 1 1 + (U 2 0 * U 2 1 + U 3 0 * U 3 1)) = 0 at h01
  constructor
  · nlinarith only [h0]
  constructor
  · nlinarith only [h1]
  · nlinarith only [h01]

/-- Cauchy--Binet in the concrete 4-by-2 real case, proved by expansion. -/
theorem boundary_minors_normalized (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryMinor U 0 ^ 2 + boundaryMinor U 1 ^ 2 + boundaryMinor U 2 ^ 2 +
      boundaryMinor U 3 ^ 2 + boundaryMinor U 4 ^ 2 + boundaryMinor U 5 ^ 2 = 1 := by
  obtain ⟨hx, hy, hxy⟩ := boundary_frame_column_identities U hU
  have hh :
      boundaryMinor U 0 ^ 2 + boundaryMinor U 1 ^ 2 + boundaryMinor U 2 ^ 2 +
        boundaryMinor U 3 ^ 2 + boundaryMinor U 4 ^ 2 + boundaryMinor U 5 ^ 2 =
      (U 0 0 ^ 2 + U 1 0 ^ 2 + U 2 0 ^ 2 + U 3 0 ^ 2) *
        (U 0 1 ^ 2 + U 1 1 ^ 2 + U 2 1 ^ 2 + U 3 1 ^ 2) -
      (U 0 0 * U 0 1 + U 1 0 * U 1 1 + U 2 0 * U 2 1 + U 3 0 * U 3 1) ^ 2 := by
    norm_num [boundaryMinor, pairEmbedding]
    ring
  rw [hh, hx, hy, hxy]
  norm_num

theorem boundary_minors_plucker (U : BoundaryFrame) :
    boundaryMinor U 0 * boundaryMinor U 5 - boundaryMinor U 1 * boundaryMinor U 4 +
      boundaryMinor U 2 * boundaryMinor U 3 = 0 := by
  norm_num [boundaryMinor, pairEmbedding]
  ring

theorem boundary_block_determinant (U : BoundaryFrame) (i : Fin 6) :
    ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det =
      boundaryMinor U i ^ 2 := by
  rw [Matrix.det_fin_two]
  fin_cases i <;>
    norm_num [boundaryProjector, boundaryMinor, pairEmbedding, Matrix.submatrix,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- A concrete canonical frame, with exactly the rows in frozen C07. -/
noncomputable def canonicalBoundaryFrame : BoundaryFrame :=
  !![Real.sqrt (2 * boundaryZ), 0;
     Real.sqrt (boundaryEta / 2), Real.sqrt (1 / 2);
     Real.sqrt (2 * boundaryZ), 0;
     -Real.sqrt (boundaryEta / 2), Real.sqrt (1 / 2)]

theorem canonical_boundary_frame_orthonormal :
    canonicalBoundaryFrame.transpose * canonicalBoundaryFrame = 1 := by
  obtain ⟨hz, he, _, _, hnorm⟩ := boundary_equality_constants
  have hr := Real.sq_sqrt (show 0 ≤ 2 * boundaryZ by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ boundaryEta / 2 by positivity)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  unfold canonicalBoundaryFrame
  generalize Real.sqrt (2 * boundaryZ) = r at *
  generalize Real.sqrt (boundaryEta / 2) = s at *
  generalize Real.sqrt ((1 : ℝ) / 2) = t at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    nlinarith only [hr, hs, ht, hnorm]

theorem canonical_boundary_frame_squared_minors (i : Fin 6) :
    boundaryMinor canonicalBoundaryFrame i ^ 2 =
      ![boundaryZ, 0, boundaryZ, boundaryZ, boundaryEta, boundaryZ] i := by
  obtain ⟨hz, he, _, _, _⟩ := boundary_equality_constants
  have hr := Real.sq_sqrt (show 0 ≤ 2 * boundaryZ by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ boundaryEta / 2 by positivity)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  unfold canonicalBoundaryFrame
  generalize Real.sqrt (2 * boundaryZ) = r at *
  generalize Real.sqrt (boundaryEta / 2) = s at *
  generalize Real.sqrt ((1 : ℝ) / 2) = t at *
  have hrt : (r * t) ^ 2 = boundaryZ := by rw [mul_pow, hr, ht]; ring
  have hst : (2 * s * t) ^ 2 = boundaryEta := by rw [mul_pow, mul_pow, hs, ht]; ring
  fin_cases i <;>
    norm_num [boundaryMinor, pairEmbedding, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    nlinarith only [hrt, hst]

theorem boundary_block_trace (U : BoundaryFrame) (hU : U.transpose * U = 1) (i : Fin 6) :
    let A := (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)
    A 0 0 + A 1 1 = 1 + boundaryMinor U i ^ 2 -
      boundaryMinor U (complementaryPair i) ^ 2 := by
  obtain ⟨hx, hy, hxy⟩ := boundary_frame_column_identities U hU
  dsimp only
  fin_cases i <;>
    norm_num [boundaryProjector, boundaryMinor, pairEmbedding, complementaryPair,
      Matrix.submatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  · linear_combination
      (1 - (U 0 1 ^ 2 + U 1 1 ^ 2)) * hx +
      (U 2 0 ^ 2 + U 3 0 ^ 2) * hy +
      (U 0 0 * U 0 1 + U 1 0 * U 1 1 - U 2 0 * U 2 1 - U 3 0 * U 3 1) * hxy
  · linear_combination
      (1 - (U 0 1 ^ 2 + U 2 1 ^ 2)) * hx +
      (U 1 0 ^ 2 + U 3 0 ^ 2) * hy +
      (U 0 0 * U 0 1 + U 2 0 * U 2 1 - U 1 0 * U 1 1 - U 3 0 * U 3 1) * hxy
  · linear_combination
      (1 - (U 0 1 ^ 2 + U 3 1 ^ 2)) * hx +
      (U 1 0 ^ 2 + U 2 0 ^ 2) * hy +
      (U 0 0 * U 0 1 + U 3 0 * U 3 1 - U 1 0 * U 1 1 - U 2 0 * U 2 1) * hxy
  · linear_combination
      (1 - (U 1 1 ^ 2 + U 2 1 ^ 2)) * hx +
      (U 0 0 ^ 2 + U 3 0 ^ 2) * hy +
      (U 1 0 * U 1 1 + U 2 0 * U 2 1 - U 0 0 * U 0 1 - U 3 0 * U 3 1) * hxy
  · linear_combination
      (1 - (U 1 1 ^ 2 + U 3 1 ^ 2)) * hx +
      (U 0 0 ^ 2 + U 2 0 ^ 2) * hy +
      (U 1 0 * U 1 1 + U 3 0 * U 3 1 - U 0 0 * U 0 1 - U 2 0 * U 2 1) * hxy
  · linear_combination
      (1 - (U 2 1 ^ 2 + U 3 1 ^ 2)) * hx +
      (U 0 0 ^ 2 + U 1 0 ^ 2) * hy +
      (U 2 0 * U 2 1 + U 3 0 * U 3 1 - U 0 0 * U 0 1 - U 1 0 * U 1 1) * hxy

noncomputable def boundaryInverseTrace (U : BoundaryFrame) (i : Fin 6) : ℝ :=
  Matrix.trace ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹

/-- The formula is algebraically valid for the total inverse as well. Game
theorems below separately enforce positive determinant on chosen blocks. -/
theorem boundary_inverse_trace_formula (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (i : Fin 6) :
    boundaryInverseTrace U i =
      (1 + boundaryMinor U i ^ 2 - boundaryMinor U (complementaryPair i) ^ 2) /
        boundaryMinor U i ^ 2 := by
  let A := (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)
  have hformula : Matrix.trace A⁻¹ = (A 0 0 + A 1 1) / A.det := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [Matrix.trace, Fin.sum_univ_succ, Ring.inverse_eq_inv]
    ring
  change Matrix.trace A⁻¹ = _
  rw [hformula]
  rw [show A.det = boundaryMinor U i ^ 2 from boundary_block_determinant U i,
    show A 0 0 + A 1 1 = _ from boundary_block_trace U hU i]

/-- The actual principal-block inverse trace bound for every real 4-by-2
frame with orthonormal columns. The witness has positive determinant, so
singular blocks are excluded rather than evaluated using a total inverse. -/
theorem boundary_frame_upper_bound (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    ∃ i : Fin 6,
      0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det ∧
      boundaryInverseTrace U i ≤ gamma := by
  have hn := boundary_minors_normalized U hU
  have hp := boundary_minors_plucker U
  have hh := real_six_minor_boundary _ _ _ _ _ _ hn hp
  rcases hh with hh | hh | hh | hh | hh | hh
  · refine ⟨0, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2
  · refine ⟨5, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2
  · refine ⟨1, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2
  · refine ⟨4, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2
  · refine ⟨2, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2
  · refine ⟨3, ?_, ?_⟩
    · rw [boundary_block_determinant]
      exact hh.1
    · rw [boundary_inverse_trace_formula U hU]
      simpa only [complementaryPair] using hh.2

/-- Five finite principal-block payoffs of the canonical frame equal gamma;
the remaining block is singular. -/
theorem canonical_boundary_frame_finite_payoffs (i : Fin 6)
    (hpos : 0 < ((boundaryProjector canonicalBoundaryFrame).submatrix
      (pairEmbedding i) (pairEmbedding i)).det) :
    boundaryInverseTrace canonicalBoundaryFrame i = gamma := by
  rw [boundary_block_determinant, canonical_boundary_frame_squared_minors] at hpos
  rw [boundary_inverse_trace_formula _ canonical_boundary_frame_orthonormal]
  simp only [canonical_boundary_frame_squared_minors]
  obtain ⟨hzpay, hepay⟩ := boundary_canonical_payoffs
  norm_num at hzpay hepay
  fin_cases i
  · simpa [complementaryPair] using hzpay
  · norm_num at hpos
  · simpa [complementaryPair] using hzpay
  · simpa [complementaryPair] using hzpay
  · simpa [complementaryPair] using hepay
  · simpa [complementaryPair] using hzpay

noncomputable def boundaryNonsingularPairs (U : BoundaryFrame) : Finset (Fin 6) := by
  classical
  exact Finset.univ.filter (fun i =>
    0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det)

theorem boundary_nonsingular_pairs_nonempty (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    (boundaryNonsingularPairs U).Nonempty := by
  obtain ⟨i, hi, _⟩ := boundary_frame_upper_bound U hU
  exact ⟨i, by simp only [boundaryNonsingularPairs, Finset.mem_filter,
    Finset.mem_univ, true_and]; exact hi⟩

/-- The finite minimum runs only over positive-determinant principal blocks. -/
noncomputable def boundaryGameValue (U : BoundaryFrame) (hU : U.transpose * U = 1) : ℝ :=
  (boundaryNonsingularPairs U).inf' (boundary_nonsingular_pairs_nonempty U hU)
    (boundaryInverseTrace U)

theorem boundary_game_value_le (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryGameValue U hU ≤ gamma := by
  obtain ⟨i, hi, ht⟩ := boundary_frame_upper_bound U hU
  have hmem : i ∈ boundaryNonsingularPairs U := by
    simp only [boundaryNonsingularPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi
  exact le_trans (Finset.inf'_le (boundaryInverseTrace U) hmem) ht

theorem boundary_game_value_eq_iff_lower (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryGameValue U hU = gamma ↔
    ∀ i : Fin 6, 0 < ((boundaryProjector U).submatrix
      (pairEmbedding i) (pairEmbedding i)).det → gamma ≤ boundaryInverseTrace U i := by
  constructor
  · intro heq i hi
    have hmem : i ∈ boundaryNonsingularPairs U := by
      simp only [boundaryNonsingularPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    have hh := Finset.inf'_le (boundaryInverseTrace U) hmem
    change boundaryGameValue U hU ≤ _ at hh
    rw [heq] at hh
    exact hh
  · intro hall
    apply le_antisymm (boundary_game_value_le U hU)
    apply (Finset.le_inf'_iff _ _).mpr
    intro i hi
    apply hall i
    simpa only [boundaryNonsingularPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hi

theorem canonical_boundary_game_value :
    boundaryGameValue canonicalBoundaryFrame canonical_boundary_frame_orthonormal = gamma := by
  apply (boundary_game_value_eq_iff_lower _ _).mpr
  intro i hi
  exact (canonical_boundary_frame_finite_payoffs i hi).ge

/-- The boundary game attains its maximum gamma on real frames. This is an
actual maximum statement for finite principal-block inverse trace payoffs. -/
theorem boundary_game_maximum :
    IsGreatest {v : ℝ | ∃ U : BoundaryFrame, ∃ hU : U.transpose * U = 1,
      v = boundaryGameValue U hU} gamma := by
  constructor
  · exact ⟨canonicalBoundaryFrame, canonical_boundary_frame_orthonormal,
      canonical_boundary_game_value.symm⟩
  · rintro v ⟨U, hU, rfl⟩
    exact boundary_game_value_le U hU

theorem boundary_frame_equality_iff (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryGameValue U hU = gamma ↔
    BoundarySortedPattern
      (max (boundaryMinor U 0 ^ 2) (boundaryMinor U 5 ^ 2))
      (min (boundaryMinor U 0 ^ 2) (boundaryMinor U 5 ^ 2))
      (max (boundaryMinor U 1 ^ 2) (boundaryMinor U 4 ^ 2))
      (min (boundaryMinor U 1 ^ 2) (boundaryMinor U 4 ^ 2))
      (max (boundaryMinor U 2 ^ 2) (boundaryMinor U 3 ^ 2))
      (min (boundaryMinor U 2 ^ 2) (boundaryMinor U 3 ^ 2)) := by
  rw [boundary_game_value_eq_iff_lower U hU]
  have hs := real_six_minor_boundary_equality_iff _ _ _ _ _ _
    (boundary_minors_normalized U hU) (boundary_minors_plucker U)
  constructor
  · intro hall
    have hh (i : Fin 6) : 0 < boundaryMinor U i ^ 2 →
        gamma ≤ (1 + boundaryMinor U i ^ 2 - boundaryMinor U (complementaryPair i) ^ 2) /
          boundaryMinor U i ^ 2 := by
      intro hi
      have hd : 0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det := by
        rw [boundary_block_determinant]; exact hi
      simpa only [boundary_inverse_trace_formula U hU i] using hall i hd
    apply hs.mp
    exact ⟨hh 0, hh 5, hh 1, hh 4, hh 2, hh 3⟩
  · intro hp
    obtain ⟨h0, h5, h1, h4, h2, h3⟩ := hs.mpr hp
    intro i hi
    rw [boundary_block_determinant] at hi
    rw [boundary_inverse_trace_formula U hU i]
    fin_cases i
    · exact h0 hi
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi

/-- Elementary 2-by-2 inverse-trace monotonicity for replacing a positive
compression of a projector by (1-eps) times itself plus eps times identity.
No general matrix inverse-order theorem is assumed. -/
theorem regularized_two_trace_le (a b c eps : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hD : 0 < a * c - b ^ 2) (he : 0 < eps) (he1 : eps ≤ 1) :
    0 < eps ^ 2 + eps * (1 - eps) * (a + c) + (1 - eps) ^ 2 * (a * c - b ^ 2) ∧
    (2 * eps + (1 - eps) * (a + c)) /
      (eps ^ 2 + eps * (1 - eps) * (a + c) + (1 - eps) ^ 2 * (a * c - b ^ 2)) ≤
      (a + c) / (a * c - b ^ 2) := by
  have hdreg : 0 < eps ^ 2 + eps * (1 - eps) * (a + c) +
      (1 - eps) ^ 2 * (a * c - b ^ 2) := by
    have he2 : 0 < eps ^ 2 := sq_pos_of_pos he
    have ht := mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr he1)) (add_nonneg ha hc)
    have hd := mul_nonneg (sq_nonneg (1 - eps)) hD.le
    linarith only [he2, ht, hd]
  have ht1 : 0 ≤ a + c - 2 * (a * c - b ^ 2) := by
    have h1 := mul_nonneg ha (sub_nonneg.mpr hc1)
    have h2 := mul_nonneg hc (sub_nonneg.mpr ha1)
    nlinarith only [h1, h2, sq_nonneg b]
  have ht2 : 0 ≤ (a + c) ^ 2 - (a + c) * (a * c - b ^ 2) - 2 * (a * c - b ^ 2) := by
    have h1 := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hc1)
    have h2 := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr ha1)
    have h3 := mul_nonneg (sq_nonneg b) (show 0 ≤ a + c + 2 by linarith)
    nlinarith only [h1, h2, h3]
  have hpos := mul_nonneg he.le (add_nonneg
    (mul_nonneg (sub_nonneg.mpr he1) ht2) (mul_nonneg he.le ht1))
  have hid : (a + c) * (eps ^ 2 + eps * (1 - eps) * (a + c) +
      (1 - eps) ^ 2 * (a * c - b ^ 2)) -
      (a * c - b ^ 2) * (2 * eps + (1 - eps) * (a + c)) =
      eps * ((1 - eps) * ((a + c) ^ 2 - (a + c) * (a * c - b ^ 2) -
        2 * (a * c - b ^ 2)) + eps * (a + c - 2 * (a * c - b ^ 2))) := by ring
  refine ⟨hdreg, (div_le_div_iff₀ hdreg hD).mpr ?_⟩
  nlinarith only [hid, hpos]

theorem boundary_projector_symmetric (U : BoundaryFrame) :
    (boundaryProjector U).transpose = boundaryProjector U := by
  simp [boundaryProjector, Matrix.transpose_mul]

theorem boundary_projector_idempotent (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryProjector U * boundaryProjector U = boundaryProjector U := by
  unfold boundaryProjector
  calc
    U * U.transpose * (U * U.transpose) = U * (U.transpose * U) * U.transpose := by
      simp only [Matrix.mul_assoc]
    _ = U * U.transpose := by rw [hU]; simp

theorem boundary_projector_diagonal_bounds (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (i : Fin 4) : 0 ≤ boundaryProjector U i i ∧ boundaryProjector U i i ≤ 1 := by
  have hs (j : Fin 4) : boundaryProjector U j i = boundaryProjector U i j := by
    exact congrArg (fun A => A i j) (boundary_projector_symmetric U)
  have hid := congrArg (fun A => A i i) (boundary_projector_idempotent U hU)
  simp only [Matrix.mul_apply] at hid
  have hsum : ∑ j : Fin 4, boundaryProjector U i j ^ 2 = boundaryProjector U i i := by
    simpa only [hs, pow_two] using hid
  have hh : boundaryProjector U i i ^ 2 ≤ ∑ j : Fin 4, boundaryProjector U i j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (boundaryProjector U i j)) (Finset.mem_univ i)
  rw [hsum] at hh
  have hn : 0 ≤ boundaryProjector U i i := by
    unfold boundaryProjector
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (U i j))
  exact ⟨hn, by nlinarith only [hh]⟩

theorem boundary_any_two_inverse_trace (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace A⁻¹ = (A 0 0 + A 1 1) / A.det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [Matrix.trace, Fin.sum_univ_succ, Ring.inverse_eq_inv]
  ring

theorem regularized_two_matrix_trace_le (A : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ)
    (hsym : A 1 0 = A 0 1)
    (ha : 0 ≤ A 0 0) (hc : 0 ≤ A 1 1) (ha1 : A 0 0 ≤ 1) (hc1 : A 1 1 ≤ 1)
    (hdet : 0 < A.det) (he : 0 < eps) (he1 : eps ≤ 1) :
    0 < ((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∧
    Matrix.trace (((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) ≤
      Matrix.trace A⁻¹ := by
  have hD : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    simpa only [Matrix.det_fin_two, hsym, pow_two] using hdet
  obtain ⟨hdreg, htrace⟩ := regularized_two_trace_le (A 0 0) (A 0 1) (A 1 1) eps
    ha hc ha1 hc1 hD he he1
  have hd : ((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      eps ^ 2 + eps * (1 - eps) * (A 0 0 + A 1 1) +
        (1 - eps) ^ 2 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by
    rw [Matrix.det_fin_two]
    norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsym]
    ring
  have ht : ((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 +
      ((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 =
      2 * eps + (1 - eps) * (A 0 0 + A 1 1) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, if_true]
    ring
  constructor
  · rw [hd]; exact hdreg
  · rw [boundary_any_two_inverse_trace, boundary_any_two_inverse_trace, hd, ht,
      Matrix.det_fin_two, hsym]
    simpa only [pow_two] using htrace

noncomputable def boundaryRegularized (U : BoundaryFrame) (eps : ℝ) : Mat4 :=
  (1 - eps) • boundaryProjector U + eps • (1 : Mat4)

theorem boundary_pair_identity (i : Fin 6) :
    (1 : Mat4).submatrix (pairEmbedding i) (pairEmbedding i) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pairEmbedding, Matrix.submatrix, Matrix.one_apply] <;> decide

theorem boundary_regularized_block (U : BoundaryFrame) (eps : ℝ) (i : Fin 6) :
    (boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i) =
      (1 - eps) • (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i) +
        eps • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext j k
  change (1 - eps) * boundaryProjector U (pairEmbedding i j) (pairEmbedding i k) +
      eps * (1 : Mat4) (pairEmbedding i j) (pairEmbedding i k) =
    (1 - eps) * boundaryProjector U (pairEmbedding i j) (pairEmbedding i k) +
      eps * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k
  rw [show (1 : Mat4) (pairEmbedding i j) (pairEmbedding i k) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) j k from
    congrArg (fun A => A j k) (boundary_pair_identity i)]

theorem boundary_regularized_block_trace_le (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) (i : Fin 6)
    (hdet : 0 < ((boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)).det) :
    0 < ((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i)).det ∧
    Matrix.trace (((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) ≤
      boundaryInverseTrace U i := by
  rw [boundary_regularized_block]
  let A := (boundaryProjector U).submatrix (pairEmbedding i) (pairEmbedding i)
  have hs : A 1 0 = A 0 1 := by
    exact congrArg (fun M => M (pairEmbedding i 0) (pairEmbedding i 1))
      (boundary_projector_symmetric U)
  obtain ⟨ha, ha1⟩ := boundary_projector_diagonal_bounds U hU (pairEmbedding i 0)
  obtain ⟨hc, hc1⟩ := boundary_projector_diagonal_bounds U hU (pairEmbedding i 1)
  exact regularized_two_matrix_trace_le A eps hs ha hc ha1 hc1 hdet he he1

/-- A finite-eps upper bound, uniform over all real frames. It avoids a
Grassmannian compactness argument in the two-level sharpness upper bound. -/
theorem boundary_regularized_upper_bound (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) :
    ∃ i : Fin 6,
      0 < ((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i)).det ∧
      Matrix.trace (((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) ≤
        gamma := by
  obtain ⟨i, hi, ht⟩ := boundary_frame_upper_bound U hU
  obtain ⟨hreg, hle⟩ := boundary_regularized_block_trace_le U hU eps he he1 i hi
  exact ⟨i, hreg, le_trans hle ht⟩

theorem regularized_two_determinant_formula (A : Matrix (Fin 2) (Fin 2) ℝ) (eps : ℝ) :
    ((1 - eps) • A + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      eps ^ 2 + eps * (1 - eps) * (A 0 0 + A 1 1) + (1 - eps) ^ 2 * A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem boundary_regularized_determinant_formula (U : BoundaryFrame)
    (hU : U.transpose * U = 1) (eps : ℝ) (i : Fin 6) :
    ((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i)).det =
      eps ^ 2 + eps * (1 - eps) *
        (1 + boundaryMinor U i ^ 2 - boundaryMinor U (complementaryPair i) ^ 2) +
      (1 - eps) ^ 2 * boundaryMinor U i ^ 2 := by
  rw [boundary_regularized_block, regularized_two_determinant_formula,
    boundary_block_trace U hU i, boundary_block_determinant]

theorem boundary_regularized_trace_formula (U : BoundaryFrame)
    (hU : U.transpose * U = 1) (eps : ℝ) (i : Fin 6) :
    Matrix.trace (((boundaryRegularized U eps).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) =
      (2 * eps + (1 - eps) *
        (1 + boundaryMinor U i ^ 2 - boundaryMinor U (complementaryPair i) ^ 2)) /
      (eps ^ 2 + eps * (1 - eps) *
        (1 + boundaryMinor U i ^ 2 - boundaryMinor U (complementaryPair i) ^ 2) +
        (1 - eps) ^ 2 * boundaryMinor U i ^ 2) := by
  rw [boundary_any_two_inverse_trace, boundary_regularized_determinant_formula U hU eps i]
  congr 1
  rw [boundary_regularized_block]
  have htrace := boundary_block_trace U hU i
  dsimp only at htrace
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, if_true]
  linear_combination (1 - eps) * htrace

theorem canonical_regularized_scalar_bound (q r eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1)
    (hqr : (q = boundaryZ ∧ r = boundaryZ) ∨
      (q = boundaryEta ∧ r = 0) ∨ (q = 0 ∧ r = boundaryEta)) :
    0 < eps ^ 2 + eps * (1 - eps) * (1 + q - r) + (1 - eps) ^ 2 * q ∧
    gamma / (1 + gamma * eps) ≤
      (2 * eps + (1 - eps) * (1 + q - r)) /
        (eps ^ 2 + eps * (1 - eps) * (1 + q - r) + (1 - eps) ^ 2 * q) := by
  obtain ⟨hz, heta, hgz, hge, hnorm⟩ := boundary_equality_constants
  obtain ⟨hg1, hg, _, _⟩ := boundary_weight_constants
  have he1' : 0 ≤ 1 - eps := sub_nonneg.mpr he1
  have heta1 : boundaryEta < 1 := by linarith only [hnorm, hz]
  have hgammaeta : gamma * boundaryEta = 1 + boundaryEta := by nlinarith only [hge]
  have hleft : 0 < 1 + gamma * eps := by positivity
  have hq : 0 ≤ q := by
    rcases hqr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hz.le
    · exact heta.le
    · exact le_rfl
  have hT : 0 ≤ 1 + q - r := by
    rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hd : 0 < eps ^ 2 + eps * (1 - eps) * (1 + q - r) + (1 - eps) ^ 2 * q := by
    have h0 := sq_pos_of_pos he
    have h1 := mul_nonneg (mul_nonneg he.le he1') hT
    have h2 := mul_nonneg (sq_nonneg (1 - eps)) hq
    linarith only [h0, h1, h2]
  refine ⟨hd, (div_le_div_iff₀ hleft hd).mpr ?_⟩
  rcases hqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hid :
        (2 * eps + (1 - eps) * (1 + boundaryZ - boundaryZ)) * (1 + gamma * eps) -
          gamma * (eps ^ 2 + eps * (1 - eps) * (1 + boundaryZ - boundaryZ) +
            (1 - eps) ^ 2 * boundaryZ) =
          3 * eps + (gamma - 1) * eps ^ 2 := by
      linear_combination -(1 - eps) ^ 2 * hgz
    have hpos := mul_nonneg hg1.le (sq_nonneg eps)
    nlinarith only [hid, hpos, he]
  · have hid :
        (2 * eps + (1 - eps) * (1 + boundaryEta - 0)) * (1 + gamma * eps) -
          gamma * (eps ^ 2 + eps * (1 - eps) * (1 + boundaryEta - 0) +
            (1 - eps) ^ 2 * boundaryEta) =
          eps * (1 - boundaryEta + 2 * gamma * boundaryEta) +
            gamma * (1 - boundaryEta) * eps ^ 2 := by
      linear_combination -hgammaeta
    have h1 : 0 ≤ eps * (1 - boundaryEta + 2 * gamma * boundaryEta) := by positivity
    have h2 : 0 ≤ gamma * (1 - boundaryEta) * eps ^ 2 := by positivity
    linarith only [hid, h1, h2]
  · have hid :
        (2 * eps + (1 - eps) * (1 + 0 - boundaryEta)) * (1 + gamma * eps) -
          gamma * (eps ^ 2 + eps * (1 - eps) * (1 + 0 - boundaryEta) +
            (1 - eps) ^ 2 * 0) =
          1 - boundaryEta + eps * (1 + boundaryEta) + gamma * eps ^ 2 := by ring
    have h1 : 0 ≤ eps * (1 + boundaryEta) := by positivity
    have h2 : 0 ≤ gamma * eps ^ 2 := by positivity
    linarith only [hid, h1, h2, heta1]

theorem canonical_boundary_regularized_lower (eps : ℝ) (he : 0 < eps) (he1 : eps ≤ 1)
    (i : Fin 6) :
    0 < ((boundaryRegularized canonicalBoundaryFrame eps).submatrix
      (pairEmbedding i) (pairEmbedding i)).det ∧
    gamma / (1 + gamma * eps) ≤
      Matrix.trace (((boundaryRegularized canonicalBoundaryFrame eps).submatrix
        (pairEmbedding i) (pairEmbedding i))⁻¹) := by
  rw [boundary_regularized_determinant_formula _ canonical_boundary_frame_orthonormal,
    boundary_regularized_trace_formula _ canonical_boundary_frame_orthonormal]
  simp only [canonical_boundary_frame_squared_minors]
  apply canonical_regularized_scalar_bound _ _ eps he he1
  fin_cases i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩

#print axioms canonical_boundary_regularized_lower
#print axioms canonical_regularized_scalar_bound
#print axioms boundary_regularized_upper_bound
#print axioms regularized_two_matrix_trace_le
#print axioms regularized_two_trace_le
#print axioms boundary_projector_diagonal_bounds
#print axioms boundary_game_maximum
#print axioms boundary_frame_equality_iff
#print axioms canonical_boundary_game_value
#print axioms boundary_frame_upper_bound
#print axioms canonical_boundary_frame_finite_payoffs

#print axioms boundary_block_trace
#print axioms boundary_inverse_trace_formula

#print axioms boundary_minors_normalized
#print axioms boundary_minors_plucker
#print axioms boundary_block_determinant
#print axioms canonical_boundary_frame_orthonormal
#print axioms canonical_boundary_frame_squared_minors
#print axioms real_six_minor_boundary_equality_iff
#print axioms real_six_minor_boundary_equality
#print axioms boundary_canonical_signed_minors
#print axioms boundary_canonical_payoffs
#print axioms real_plucker_absolute_cases
#print axioms weighted_complementary_any_root_bound
#print axioms real_six_minor_boundary

end PriceOfChoosingTwo
