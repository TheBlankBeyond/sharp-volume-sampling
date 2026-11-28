import PriceOfChoosingTwo.Core
import Mathlib.Tactic.LinearCombination

namespace PriceOfChoosingTwo

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable def g0 (t p q r : ℝ) : ℝ := (((p + q + r + t) * (r + (2 * q) + (3 * p) + (4 * t))) + (-1 * h * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))))
noncomputable def feasibility (t p q r : ℝ) : ℝ := ((h * (p + q + r + (2 * t)) * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))) + (-1 * t * (p + q + r + t) * (r + (2 * q) + (3 * p) + (4 * t))))
noncomputable def g1 (t p q r : ℝ) : ℝ := ((h * (p + (2 * t)) * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))) + (-1 * t * (p + t) * (r + (2 * q) + (3 * p) + (4 * t))))
noncomputable def g2 (t p q r : ℝ) : ℝ := ((-1 * (h ^ 2) * (((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t))) ^ 2)) + (h * (((p + t) * (p + q + (2 * t))) + ((q + (3 * p) + (4 * t)) * (p + q + r + t))) * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))) + (-1 * (p + t) * (p + q + (2 * t)) * (p + q + r + t) * (r + (2 * q) + (3 * p) + (4 * t))))
noncomputable def g3 (t p q r : ℝ) : ℝ := (((((-1 + (2 * h)) * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))) + ((p + t) * (p + q + (2 * t)))) * (((p + q + r + t) * (r + (2 * q) + (3 * p) + (4 * t))) + (-1 * h * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))))) + (h * (q + r) * (p + q + r + t) * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))))
noncomputable def g4 (t p q r : ℝ) : ℝ := ((-1 * (p + (2 * t)) * (r + (2 * p) + (2 * q) + (2 * t))) + (2 * h * ((t * (p + t)) + (t * (p + q + t)) + (t * (p + q + r + t)) + ((p + t) * (p + q + t)) + ((p + t) * (p + q + r + t)) + ((p + q + t) * (p + q + r + t)))))

theorem g0_expansion (t p q r : ℝ) : g0 t p q r = ((4 + (-6 * h)) * (t ^ 2)) + (1 * (r ^ 2)) + ((3 + (-1 * h)) * (q * r)) + ((2 + (-1 * h)) * (q ^ 2)) + ((4 + (-2 * h)) * (p * r)) + ((5 + (-4 * h)) * (p * q)) + ((3 + (-3 * h)) * (p ^ 2)) + ((5 + (-3 * h)) * (r * t)) + ((6 + (-6 * h)) * (q * t)) + ((7 + (-9 * h)) * (p * t)) := by
  unfold g0
  ring

theorem g0_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < g0 t p q r := by
  rw [g0_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < (4 + (-6 * h)) := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < 1 := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < (3 + (-1 * h)) := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (2 + (-1 * h)) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (4 + (-2 * h)) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (5 + (-4 * h)) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (3 + (-3 * h)) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (5 + (-3 * h)) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (6 + (-6 * h)) := by linarith [hb.1, hb.2]
  have hc9 : (0 : ℝ) < (7 + (-9 * h)) := by linarith [hb.1, hb.2]
  positivity

#print axioms g0_positive

theorem feasibility_expansion (t p q r : ℝ) : feasibility t p q r = (t * (h ^ 2 * (2*t-r) ^ 2 + (8*h^2-1)*t*r)) + ((h * (q * (r ^ 2))) + ((2 * h) * (r * (q ^ 2))) + (h * (q ^ 3)) + ((2 * h) * (p * (r ^ 2))) + ((7 * h) * (p * q * r)) + ((5 * h) * (p * (q ^ 2))) + ((5 * h) * (r * (p ^ 2))) + ((7 * h) * (q * (p ^ 2))) + ((3 * h) * (p ^ 3)) + ((-3 + (11 * h)) * (q * r * t)) + ((-2 + (8 * h)) * (t * (q ^ 2))) + ((-4 + (16 * h)) * (p * r * t)) + ((-5 + (23 * h)) * (p * q * t)) + ((-3 + (15 * h)) * (t * (p ^ 2))) + ((-6 + (18 * h)) * (q * (t ^ 2))) + ((-7 + (24 * h)) * (p * (t ^ 2)))) := by
  unfold feasibility
  linear_combination ((t * ((-1 * (r ^ 2)) + (-4 * (t ^ 2)) + (-4 * r * t)))) * h_quadratic

theorem feasibility_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < feasibility t p q r := by
  rw [feasibility_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < h := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < h := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (7 * h) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (5 * h) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (5 * h) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (7 * h) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (3 * h) := by linarith [hb.1, hb.2]
  have hc9 : (0 : ℝ) < (-3 + (11 * h)) := by linarith [hb.1, hb.2]
  have hc10 : (0 : ℝ) < (-2 + (8 * h)) := by linarith [hb.1, hb.2]
  have hc11 : (0 : ℝ) < (-4 + (16 * h)) := by linarith [hb.1, hb.2]
  have hc12 : (0 : ℝ) < (-5 + (23 * h)) := by linarith [hb.1, hb.2]
  have hc13 : (0 : ℝ) < (-3 + (15 * h)) := by linarith [hb.1, hb.2]
  have hc14 : (0 : ℝ) < (-6 + (18 * h)) := by linarith [hb.1, hb.2]
  have hc15 : (0 : ℝ) < (-7 + (24 * h)) := by linarith [hb.1, hb.2]
  have hq8 : 0 < 8*h^2-1 := by nlinarith [h_quadratic, hb.1, hb.2]
  have hh2 : 0 < h^2 := sq_pos_of_pos h_pos
  have hcore : 0 < h ^ 2 * (2*t-r) ^ 2 + (8*h^2-1)*t*r := by
    by_cases hz : r = 0
    · subst r; simp only [sub_zero, mul_zero, add_zero]; positivity
    · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      have hfirst : 0 ≤ h^2*(2*t-r)^2 := mul_nonneg (le_of_lt hh2) (sq_nonneg _)
      have hsecond : 0 < (8*h^2-1)*t*r := by positivity
      linarith
  positivity

#print axioms feasibility_positive

theorem g1_expansion (t p q r : ℝ) : g1 t p q r = ((-4 + (12 * h)) * (t ^ 3)) + (h * (p * q * r)) + (h * (p * (q ^ 2))) + ((2 * h) * (r * (p ^ 2))) + ((4 * h) * (q * (p ^ 2))) + ((3 * h) * (p ^ 3)) + ((2 * h) * (q * r * t)) + ((2 * h) * (t * (q ^ 2))) + ((-1 + (7 * h)) * (p * r * t)) + ((-2 + (14 * h)) * (p * q * t)) + ((-3 + (15 * h)) * (t * (p ^ 2))) + ((-1 + (6 * h)) * (r * (t ^ 2))) + ((-2 + (12 * h)) * (q * (t ^ 2))) + ((-7 + (24 * h)) * (p * (t ^ 2))) := by
  unfold g1
  ring

theorem g1_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < g1 t p q r := by
  rw [g1_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < (-4 + (12 * h)) := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < h := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < h := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (4 * h) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (3 * h) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (-1 + (7 * h)) := by linarith [hb.1, hb.2]
  have hc9 : (0 : ℝ) < (-2 + (14 * h)) := by linarith [hb.1, hb.2]
  have hc10 : (0 : ℝ) < (-3 + (15 * h)) := by linarith [hb.1, hb.2]
  have hc11 : (0 : ℝ) < (-1 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc12 : (0 : ℝ) < (-2 + (12 * h)) := by linarith [hb.1, hb.2]
  have hc13 : (0 : ℝ) < (-7 + (24 * h)) := by linarith [hb.1, hb.2]
  positivity

#print axioms g1_positive

theorem g2_expansion (t p q r : ℝ) : g2 t p q r = ((28 + (-72 * h)) * (t ^ 4)) + ((1 + (-2 * h)) * ((q ^ 2) * (r ^ 2))) + ((2 + (-4 * h)) * (r * (q ^ 3))) + ((1 + (-2 * h)) * (q ^ 4)) + ((3 + (-7 * h)) * (p * q * (r ^ 2))) + ((9 + (-22 * h)) * (p * r * (q ^ 2))) + ((6 + (-15 * h)) * (p * (q ^ 3))) + ((3 + (-6 * h)) * ((p ^ 2) * (r ^ 2))) + ((15 + (-37 * h)) * (q * r * (p ^ 2))) + ((15 + (-39 * h)) * ((p ^ 2) * (q ^ 2))) + ((8 + (-19 * h)) * (r * (p ^ 3))) + ((16 + (-41 * h)) * (q * (p ^ 3))) + ((6 + (-15 * h)) * (p ^ 4)) + ((5 + (-11 * h)) * (q * t * (r ^ 2))) + ((15 + (-35 * h)) * (r * t * (q ^ 2))) + ((10 + (-24 * h)) * (t * (q ^ 3))) + ((9 + (-19 * h)) * (p * t * (r ^ 2))) + ((48 + (-118 * h)) * (p * q * r * t)) + ((49 + (-125 * h)) * (p * t * (q ^ 2))) + ((37 + (-91 * h)) * (r * t * (p ^ 2))) + ((77 + (-197 * h)) * (q * t * (p ^ 2))) + ((38 + (-96 * h)) * (t * (p ^ 3))) + ((7 + (-15 * h)) * ((r ^ 2) * (t ^ 2))) + ((37 + (-90 * h)) * (q * r * (t ^ 2))) + ((38 + (-96 * h)) * ((q ^ 2) * (t ^ 2))) + ((55 + (-138 * h)) * (p * r * (t ^ 2))) + ((117 + (-300 * h)) * (p * q * (t ^ 2))) + ((86 + (-219 * h)) * ((p ^ 2) * (t ^ 2))) + ((26 + (-66 * h)) * (r * (t ^ 3))) + ((56 + (-144 * h)) * (q * (t ^ 3))) + ((82 + (-210 * h)) * (p * (t ^ 3))) := by
  unfold g2
  linear_combination (((-1 * (q ^ 4)) + (-36 * (t ^ 4)) + (-9 * (p ^ 4)) + (-1 * (q ^ 2) * (r ^ 2)) + (-117 * (p ^ 2) * (t ^ 2)) + (-108 * p * (t ^ 3)) + (-72 * q * (t ^ 3)) + (-54 * t * (p ^ 3)) + (-48 * (q ^ 2) * (t ^ 2)) + (-36 * r * (t ^ 3)) + (-24 * q * (p ^ 3)) + (-22 * (p ^ 2) * (q ^ 2)) + (-12 * r * (p ^ 3)) + (-12 * t * (q ^ 3)) + (-9 * (r ^ 2) * (t ^ 2)) + (-8 * p * (q ^ 3)) + (-4 * (p ^ 2) * (r ^ 2)) + (-2 * r * (q ^ 3)) + (-156 * p * q * (t ^ 2)) + (-108 * q * t * (p ^ 2)) + (-78 * p * r * (t ^ 2)) + (-66 * p * t * (q ^ 2)) + (-54 * r * t * (p ^ 2)) + (-48 * q * r * (t ^ 2)) + (-22 * q * r * (p ^ 2)) + (-18 * r * t * (q ^ 2)) + (-12 * p * r * (q ^ 2)) + (-12 * p * t * (r ^ 2)) + (-6 * q * t * (r ^ 2)) + (-4 * p * q * (r ^ 2)) + (-66 * p * q * r * t))) * h_quadratic

theorem g2_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < g2 t p q r := by
  rw [g2_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < (28 + (-72 * h)) := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < (1 + (-2 * h)) := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < (2 + (-4 * h)) := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (1 + (-2 * h)) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (3 + (-7 * h)) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (9 + (-22 * h)) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (6 + (-15 * h)) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (3 + (-6 * h)) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (15 + (-37 * h)) := by linarith [hb.1, hb.2]
  have hc9 : (0 : ℝ) < (15 + (-39 * h)) := by linarith [hb.1, hb.2]
  have hc10 : (0 : ℝ) < (8 + (-19 * h)) := by linarith [hb.1, hb.2]
  have hc11 : (0 : ℝ) < (16 + (-41 * h)) := by linarith [hb.1, hb.2]
  have hc12 : (0 : ℝ) < (6 + (-15 * h)) := by linarith [hb.1, hb.2]
  have hc13 : (0 : ℝ) < (5 + (-11 * h)) := by linarith [hb.1, hb.2]
  have hc14 : (0 : ℝ) < (15 + (-35 * h)) := by linarith [hb.1, hb.2]
  have hc15 : (0 : ℝ) < (10 + (-24 * h)) := by linarith [hb.1, hb.2]
  have hc16 : (0 : ℝ) < (9 + (-19 * h)) := by linarith [hb.1, hb.2]
  have hc17 : (0 : ℝ) < (48 + (-118 * h)) := by linarith [hb.1, hb.2]
  have hc18 : (0 : ℝ) < (49 + (-125 * h)) := by linarith [hb.1, hb.2]
  have hc19 : (0 : ℝ) < (37 + (-91 * h)) := by linarith [hb.1, hb.2]
  have hc20 : (0 : ℝ) < (77 + (-197 * h)) := by linarith [hb.1, hb.2]
  have hc21 : (0 : ℝ) < (38 + (-96 * h)) := by linarith [hb.1, hb.2]
  have hc22 : (0 : ℝ) < (7 + (-15 * h)) := by linarith [hb.1, hb.2]
  have hc23 : (0 : ℝ) < (37 + (-90 * h)) := by linarith [hb.1, hb.2]
  have hc24 : (0 : ℝ) < (38 + (-96 * h)) := by linarith [hb.1, hb.2]
  have hc25 : (0 : ℝ) < (55 + (-138 * h)) := by linarith [hb.1, hb.2]
  have hc26 : (0 : ℝ) < (117 + (-300 * h)) := by linarith [hb.1, hb.2]
  have hc27 : (0 : ℝ) < (86 + (-219 * h)) := by linarith [hb.1, hb.2]
  have hc28 : (0 : ℝ) < (26 + (-66 * h)) := by linarith [hb.1, hb.2]
  have hc29 : (0 : ℝ) < (56 + (-144 * h)) := by linarith [hb.1, hb.2]
  have hc30 : (0 : ℝ) < (82 + (-210 * h)) := by linarith [hb.1, hb.2]
  positivity

#print axioms g2_positive

theorem g3_expansion (t p q r : ℝ) : g3 t p q r = ((56 + (-144 * h)) * (t ^ 4)) + ((-1 + (3 * h)) * (q * (r ^ 3))) + ((-2 + (6 * h)) * ((q ^ 2) * (r ^ 2))) + ((-1 + (3 * h)) * (r * (q ^ 3))) + ((-2 + (6 * h)) * (p * (r ^ 3))) + ((-5 + (17 * h)) * (p * q * (r ^ 2))) + ((2 + h) * (p * r * (q ^ 2))) + ((5 + (-10 * h)) * (p * (q ^ 3))) + ((-2 + (7 * h)) * ((p ^ 2) * (r ^ 2))) + ((13 + (-25 * h)) * (q * r * (p ^ 2))) + ((22 + (-50 * h)) * ((p ^ 2) * (q ^ 2))) + ((10 + (-23 * h)) * (r * (p ^ 3))) + ((29 + (-70 * h)) * (q * (p ^ 3))) + ((12 + (-30 * h)) * (p ^ 4)) + ((-3 + (9 * h)) * (t * (r ^ 3))) + ((-7 + (23 * h)) * (q * t * (r ^ 2))) + ((4 + (-4 * h)) * (r * t * (q ^ 2))) + ((8 + (-18 * h)) * (t * (q ^ 3))) + ((-4 + (16 * h)) * (p * t * (r ^ 2))) + ((45 + (-95 * h)) * (p * q * r * t)) + ((70 + (-166 * h)) * (p * t * (q ^ 2))) + ((51 + (-119 * h)) * (r * t * (p ^ 2))) + ((138 + (-340 * h)) * (q * t * (p ^ 2))) + ((76 + (-192 * h)) * (t * (p ^ 3))) + ((-1 + (6 * h)) * ((r ^ 2) * (t ^ 2))) + ((37 + (-84 * h)) * (q * r * (t ^ 2))) + ((54 + (-132 * h)) * ((q ^ 2) * (t ^ 2))) + ((81 + (-192 * h)) * (p * r * (t ^ 2))) + ((209 + (-522 * h)) * (p * q * (t ^ 2))) + ((172 + (-438 * h)) * ((p ^ 2) * (t ^ 2))) + ((40 + (-96 * h)) * (r * (t ^ 3))) + ((100 + (-252 * h)) * (q * (t ^ 3))) + ((164 + (-420 * h)) * (p * (t ^ 3))) := by
  unfold g3
  linear_combination (((-72 * (t ^ 4)) + (-18 * (p ^ 4)) + (-2 * (q ^ 4)) + (-234 * (p ^ 2) * (t ^ 2)) + (-216 * p * (t ^ 3)) + (-144 * q * (t ^ 3)) + (-108 * t * (p ^ 3)) + (-96 * (q ^ 2) * (t ^ 2)) + (-72 * r * (t ^ 3)) + (-48 * q * (p ^ 3)) + (-44 * (p ^ 2) * (q ^ 2)) + (-24 * r * (p ^ 3)) + (-24 * t * (q ^ 3)) + (-18 * (r ^ 2) * (t ^ 2)) + (-16 * p * (q ^ 3)) + (-8 * (p ^ 2) * (r ^ 2)) + (-4 * r * (q ^ 3)) + (-2 * (q ^ 2) * (r ^ 2)) + (-312 * p * q * (t ^ 2)) + (-216 * q * t * (p ^ 2)) + (-156 * p * r * (t ^ 2)) + (-132 * p * t * (q ^ 2)) + (-108 * r * t * (p ^ 2)) + (-96 * q * r * (t ^ 2)) + (-44 * q * r * (p ^ 2)) + (-36 * r * t * (q ^ 2)) + (-24 * p * r * (q ^ 2)) + (-24 * p * t * (r ^ 2)) + (-12 * q * t * (r ^ 2)) + (-8 * p * q * (r ^ 2)) + (-132 * p * q * r * t))) * h_quadratic

theorem g3_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < g3 t p q r := by
  rw [g3_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < (56 + (-144 * h)) := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < (-1 + (3 * h)) := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < (-2 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (-1 + (3 * h)) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (-2 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (-5 + (17 * h)) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (2 + h) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (5 + (-10 * h)) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (-2 + (7 * h)) := by linarith [hb.1, hb.2]
  have hc9 : (0 : ℝ) < (13 + (-25 * h)) := by linarith [hb.1, hb.2]
  have hc10 : (0 : ℝ) < (22 + (-50 * h)) := by linarith [hb.1, hb.2]
  have hc11 : (0 : ℝ) < (10 + (-23 * h)) := by linarith [hb.1, hb.2]
  have hc12 : (0 : ℝ) < (29 + (-70 * h)) := by linarith [hb.1, hb.2]
  have hc13 : (0 : ℝ) < (12 + (-30 * h)) := by linarith [hb.1, hb.2]
  have hc14 : (0 : ℝ) < (-3 + (9 * h)) := by linarith [hb.1, hb.2]
  have hc15 : (0 : ℝ) < (-7 + (23 * h)) := by linarith [hb.1, hb.2]
  have hc16 : (0 : ℝ) < (4 + (-4 * h)) := by linarith [hb.1, hb.2]
  have hc17 : (0 : ℝ) < (8 + (-18 * h)) := by linarith [hb.1, hb.2]
  have hc18 : (0 : ℝ) < (-4 + (16 * h)) := by linarith [hb.1, hb.2]
  have hc19 : (0 : ℝ) < (45 + (-95 * h)) := by linarith [hb.1, hb.2]
  have hc20 : (0 : ℝ) < (70 + (-166 * h)) := by linarith [hb.1, hb.2]
  have hc21 : (0 : ℝ) < (51 + (-119 * h)) := by linarith [hb.1, hb.2]
  have hc22 : (0 : ℝ) < (138 + (-340 * h)) := by linarith [hb.1, hb.2]
  have hc23 : (0 : ℝ) < (76 + (-192 * h)) := by linarith [hb.1, hb.2]
  have hc24 : (0 : ℝ) < (-1 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc25 : (0 : ℝ) < (37 + (-84 * h)) := by linarith [hb.1, hb.2]
  have hc26 : (0 : ℝ) < (54 + (-132 * h)) := by linarith [hb.1, hb.2]
  have hc27 : (0 : ℝ) < (81 + (-192 * h)) := by linarith [hb.1, hb.2]
  have hc28 : (0 : ℝ) < (209 + (-522 * h)) := by linarith [hb.1, hb.2]
  have hc29 : (0 : ℝ) < (172 + (-438 * h)) := by linarith [hb.1, hb.2]
  have hc30 : (0 : ℝ) < (40 + (-96 * h)) := by linarith [hb.1, hb.2]
  have hc31 : (0 : ℝ) < (100 + (-252 * h)) := by linarith [hb.1, hb.2]
  have hc32 : (0 : ℝ) < (164 + (-420 * h)) := by linarith [hb.1, hb.2]
  positivity

#print axioms g3_positive

theorem g4_expansion (t p q r : ℝ) : g4 t p q r = ((-4 + (12 * h)) * (t ^ 2)) + ((2 * h) * (q * r)) + ((2 * h) * (q ^ 2)) + ((-1 + (4 * h)) * (p * r)) + ((-2 + (8 * h)) * (p * q)) + ((-2 + (6 * h)) * (p ^ 2)) + ((-2 + (6 * h)) * (r * t)) + ((-4 + (12 * h)) * (q * t)) + ((-6 + (18 * h)) * (p * t)) := by
  unfold g4
  ring

theorem g4_positive (t p q r : ℝ) (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 < g4 t p q r := by
  rw [g4_expansion]
  have hb := h_bounds
  have hc0 : (0 : ℝ) < (-4 + (12 * h)) := by linarith [hb.1, hb.2]
  have hc1 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc2 : (0 : ℝ) < (2 * h) := by linarith [hb.1, hb.2]
  have hc3 : (0 : ℝ) < (-1 + (4 * h)) := by linarith [hb.1, hb.2]
  have hc4 : (0 : ℝ) < (-2 + (8 * h)) := by linarith [hb.1, hb.2]
  have hc5 : (0 : ℝ) < (-2 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc6 : (0 : ℝ) < (-2 + (6 * h)) := by linarith [hb.1, hb.2]
  have hc7 : (0 : ℝ) < (-4 + (12 * h)) := by linarith [hb.1, hb.2]
  have hc8 : (0 : ℝ) < (-6 + (18 * h)) := by linarith [hb.1, hb.2]
  positivity

#print axioms g4_positive

end PriceOfChoosingTwo
