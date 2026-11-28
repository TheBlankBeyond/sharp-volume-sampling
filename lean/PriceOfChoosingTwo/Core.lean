import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact algebraic supplement. No matrix theorem is claimed by this file. -/
namespace PriceOfChoosingTwo

noncomputable def h : ℝ := (3 - Real.sqrt 5) / 2
noncomputable def cStar : ℝ := (3 + Real.sqrt 5) / 6
noncomputable def gamma : ℝ := 3 + Real.sqrt 5

theorem sqrt5_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

theorem h_quadratic : h ^ 2 = 3 * h - 1 := by
  unfold h
  nlinarith [sqrt5_sq]

theorem h_bounds : (381966 : ℝ) / 1000000 < h ∧ h < (381967 : ℝ) / 1000000 := by
  have hp := Real.sqrt_nonneg (5 : ℝ)
  have hs := sqrt5_sq
  unfold h
  constructor <;> nlinarith

theorem h_pos : 0 < h := by have hb := h_bounds; linarith

theorem h_lt_one : h < 1 := by have hb := h_bounds; linarith

theorem constants_reciprocal : cStar * (3 * h) = 1 := by
  unfold cStar h
  nlinarith [sqrt5_sq]

theorem gamma_relation : gamma / 6 = cStar := by unfold gamma cStar; ring

#print axioms h_quadratic
#print axioms h_bounds
#print axioms constants_reciprocal

end PriceOfChoosingTwo
