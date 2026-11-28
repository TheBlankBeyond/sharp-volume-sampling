import PriceOfChoosingTwo.Certificates
import Mathlib.Data.Finset.Powerset

namespace PriceOfChoosingTwo
set_option maxHeartbeats 2000000

theorem g1_pure_bound (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ g1 t p q r - ((-4 + (12 * h))*(t ^ 3) + (3 * h)*(p ^ 3)) := by
  have hi : g1 t p q r - ((-4 + (12 * h))*(t ^ 3) + (3 * h)*(p ^ 3)) = (-7 + (24 * h))*(p * (t ^ 2)) + (-2 + (12 * h))*(q * (t ^ 2)) + (-1 + (6 * h))*(r * (t ^ 2)) + (-3 + (15 * h))*(t * (p ^ 2)) + (-2 + (14 * h))*(p * q * t) + (-1 + (7 * h))*(p * r * t) + (2 * h)*(t * (q ^ 2)) + (2 * h)*(q * r * t) + (4 * h)*(q * (p ^ 2)) + (2 * h)*(r * (p ^ 2)) + h*(p * (q ^ 2)) + h*(p * q * r) := by
    rw [g1_expansion]
    ring
  rw [hi]
  have hb := h_bounds
  have hc0 : (0:ℝ) < (-7 + (24 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < (-2 + (12 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < (-1 + (6 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < (-3 + (15 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < (-2 + (14 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < (-1 + (7 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < (2 * h) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < (2 * h) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < (4 * h) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < (2 * h) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < h := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < h := by linarith [hb.1,hb.2]
  positivity

theorem g1_zero_iff (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    g1 t p q r = 0 ↔ (t = 0 ∧ p = 0) := by
  constructor
  · intro hz
    have hb := h_bounds
    have hbound := g1_pure_bound t p q r ht hp hq hr
    have hc0 : (0:ℝ) < (-4 + (12 * h)) := by linarith [hb.1,hb.2]
    have hn0 : 0 ≤ (-4 + (12 * h))*t^3 := by positivity
    have hc1 : (0:ℝ) < (3 * h) := by linarith [hb.1,hb.2]
    have hn1 : 0 ≤ (3 * h)*p^3 := by positivity
    have he0 : t = 0 := by
      have he : (-4 + (12 * h))*t^3 = 0 := by rw [hz] at hbound; linarith
      have hpow : t^3 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc0)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he1 : p = 0 := by
      have he : (3 * h)*p^3 = 0 := by rw [hz] at hbound; linarith
      have hpow : p^3 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc1)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    exact ⟨he0,he1⟩
  · rintro ⟨ht,hp⟩
    subst t; subst p; unfold g1; ring

#print axioms g1_zero_iff

theorem g2_pure_bound (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ g2 t p q r - ((28 + (-72 * h))*(t ^ 4) + (6 + (-15 * h))*(p ^ 4) + (1 + (-2 * h))*(q ^ 4)) := by
  have hi : g2 t p q r - ((28 + (-72 * h))*(t ^ 4) + (6 + (-15 * h))*(p ^ 4) + (1 + (-2 * h))*(q ^ 4)) = (82 + (-210 * h))*(p * (t ^ 3)) + (56 + (-144 * h))*(q * (t ^ 3)) + (26 + (-66 * h))*(r * (t ^ 3)) + (86 + (-219 * h))*((p ^ 2) * (t ^ 2)) + (117 + (-300 * h))*(p * q * (t ^ 2)) + (55 + (-138 * h))*(p * r * (t ^ 2)) + (38 + (-96 * h))*((q ^ 2) * (t ^ 2)) + (37 + (-90 * h))*(q * r * (t ^ 2)) + (7 + (-15 * h))*((r ^ 2) * (t ^ 2)) + (38 + (-96 * h))*(t * (p ^ 3)) + (77 + (-197 * h))*(q * t * (p ^ 2)) + (37 + (-91 * h))*(r * t * (p ^ 2)) + (49 + (-125 * h))*(p * t * (q ^ 2)) + (48 + (-118 * h))*(p * q * r * t) + (9 + (-19 * h))*(p * t * (r ^ 2)) + (10 + (-24 * h))*(t * (q ^ 3)) + (15 + (-35 * h))*(r * t * (q ^ 2)) + (5 + (-11 * h))*(q * t * (r ^ 2)) + (16 + (-41 * h))*(q * (p ^ 3)) + (8 + (-19 * h))*(r * (p ^ 3)) + (15 + (-39 * h))*((p ^ 2) * (q ^ 2)) + (15 + (-37 * h))*(q * r * (p ^ 2)) + (3 + (-6 * h))*((p ^ 2) * (r ^ 2)) + (6 + (-15 * h))*(p * (q ^ 3)) + (9 + (-22 * h))*(p * r * (q ^ 2)) + (3 + (-7 * h))*(p * q * (r ^ 2)) + (2 + (-4 * h))*(r * (q ^ 3)) + (1 + (-2 * h))*((q ^ 2) * (r ^ 2)) := by
    rw [g2_expansion]
    ring
  rw [hi]
  have hb := h_bounds
  have hc0 : (0:ℝ) < (82 + (-210 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < (56 + (-144 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < (26 + (-66 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < (86 + (-219 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < (117 + (-300 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < (55 + (-138 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < (38 + (-96 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < (37 + (-90 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < (7 + (-15 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < (38 + (-96 * h)) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < (77 + (-197 * h)) := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < (37 + (-91 * h)) := by linarith [hb.1,hb.2]
  have hc12 : (0:ℝ) < (49 + (-125 * h)) := by linarith [hb.1,hb.2]
  have hc13 : (0:ℝ) < (48 + (-118 * h)) := by linarith [hb.1,hb.2]
  have hc14 : (0:ℝ) < (9 + (-19 * h)) := by linarith [hb.1,hb.2]
  have hc15 : (0:ℝ) < (10 + (-24 * h)) := by linarith [hb.1,hb.2]
  have hc16 : (0:ℝ) < (15 + (-35 * h)) := by linarith [hb.1,hb.2]
  have hc17 : (0:ℝ) < (5 + (-11 * h)) := by linarith [hb.1,hb.2]
  have hc18 : (0:ℝ) < (16 + (-41 * h)) := by linarith [hb.1,hb.2]
  have hc19 : (0:ℝ) < (8 + (-19 * h)) := by linarith [hb.1,hb.2]
  have hc20 : (0:ℝ) < (15 + (-39 * h)) := by linarith [hb.1,hb.2]
  have hc21 : (0:ℝ) < (15 + (-37 * h)) := by linarith [hb.1,hb.2]
  have hc22 : (0:ℝ) < (3 + (-6 * h)) := by linarith [hb.1,hb.2]
  have hc23 : (0:ℝ) < (6 + (-15 * h)) := by linarith [hb.1,hb.2]
  have hc24 : (0:ℝ) < (9 + (-22 * h)) := by linarith [hb.1,hb.2]
  have hc25 : (0:ℝ) < (3 + (-7 * h)) := by linarith [hb.1,hb.2]
  have hc26 : (0:ℝ) < (2 + (-4 * h)) := by linarith [hb.1,hb.2]
  have hc27 : (0:ℝ) < (1 + (-2 * h)) := by linarith [hb.1,hb.2]
  positivity

theorem g2_zero_iff (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    g2 t p q r = 0 ↔ (t = 0 ∧ p = 0 ∧ q = 0) := by
  constructor
  · intro hz
    have hb := h_bounds
    have hbound := g2_pure_bound t p q r ht hp hq hr
    have hc0 : (0:ℝ) < (28 + (-72 * h)) := by linarith [hb.1,hb.2]
    have hn0 : 0 ≤ (28 + (-72 * h))*t^4 := by positivity
    have hc1 : (0:ℝ) < (6 + (-15 * h)) := by linarith [hb.1,hb.2]
    have hn1 : 0 ≤ (6 + (-15 * h))*p^4 := by positivity
    have hc2 : (0:ℝ) < (1 + (-2 * h)) := by linarith [hb.1,hb.2]
    have hn2 : 0 ≤ (1 + (-2 * h))*q^4 := by positivity
    have he0 : t = 0 := by
      have he : (28 + (-72 * h))*t^4 = 0 := by rw [hz] at hbound; linarith
      have hpow : t^4 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc0)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he1 : p = 0 := by
      have he : (6 + (-15 * h))*p^4 = 0 := by rw [hz] at hbound; linarith
      have hpow : p^4 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc1)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he2 : q = 0 := by
      have he : (1 + (-2 * h))*q^4 = 0 := by rw [hz] at hbound; linarith
      have hpow : q^4 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc2)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    exact ⟨he0,he1,he2⟩
  · rintro ⟨ht,hp,hq⟩
    subst t; subst p; subst q; unfold g2; ring

#print axioms g2_zero_iff

theorem g3_pure_bound (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ g3 t p q r - ((56 + (-144 * h))*(t ^ 4) + (12 + (-30 * h))*(p ^ 4)) := by
  have hi : g3 t p q r - ((56 + (-144 * h))*(t ^ 4) + (12 + (-30 * h))*(p ^ 4)) = (164 + (-420 * h))*(p * (t ^ 3)) + (100 + (-252 * h))*(q * (t ^ 3)) + (40 + (-96 * h))*(r * (t ^ 3)) + (172 + (-438 * h))*((p ^ 2) * (t ^ 2)) + (209 + (-522 * h))*(p * q * (t ^ 2)) + (81 + (-192 * h))*(p * r * (t ^ 2)) + (54 + (-132 * h))*((q ^ 2) * (t ^ 2)) + (37 + (-84 * h))*(q * r * (t ^ 2)) + (-1 + (6 * h))*((r ^ 2) * (t ^ 2)) + (76 + (-192 * h))*(t * (p ^ 3)) + (138 + (-340 * h))*(q * t * (p ^ 2)) + (51 + (-119 * h))*(r * t * (p ^ 2)) + (70 + (-166 * h))*(p * t * (q ^ 2)) + (45 + (-95 * h))*(p * q * r * t) + (-4 + (16 * h))*(p * t * (r ^ 2)) + (8 + (-18 * h))*(t * (q ^ 3)) + (4 + (-4 * h))*(r * t * (q ^ 2)) + (-7 + (23 * h))*(q * t * (r ^ 2)) + (-3 + (9 * h))*(t * (r ^ 3)) + (29 + (-70 * h))*(q * (p ^ 3)) + (10 + (-23 * h))*(r * (p ^ 3)) + (22 + (-50 * h))*((p ^ 2) * (q ^ 2)) + (13 + (-25 * h))*(q * r * (p ^ 2)) + (-2 + (7 * h))*((p ^ 2) * (r ^ 2)) + (5 + (-10 * h))*(p * (q ^ 3)) + (2 + h)*(p * r * (q ^ 2)) + (-5 + (17 * h))*(p * q * (r ^ 2)) + (-2 + (6 * h))*(p * (r ^ 3)) + (-1 + (3 * h))*(r * (q ^ 3)) + (-2 + (6 * h))*((q ^ 2) * (r ^ 2)) + (-1 + (3 * h))*(q * (r ^ 3)) := by
    rw [g3_expansion]
    ring
  rw [hi]
  have hb := h_bounds
  have hc0 : (0:ℝ) < (164 + (-420 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < (100 + (-252 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < (40 + (-96 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < (172 + (-438 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < (209 + (-522 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < (81 + (-192 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < (54 + (-132 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < (37 + (-84 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < (-1 + (6 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < (76 + (-192 * h)) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < (138 + (-340 * h)) := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < (51 + (-119 * h)) := by linarith [hb.1,hb.2]
  have hc12 : (0:ℝ) < (70 + (-166 * h)) := by linarith [hb.1,hb.2]
  have hc13 : (0:ℝ) < (45 + (-95 * h)) := by linarith [hb.1,hb.2]
  have hc14 : (0:ℝ) < (-4 + (16 * h)) := by linarith [hb.1,hb.2]
  have hc15 : (0:ℝ) < (8 + (-18 * h)) := by linarith [hb.1,hb.2]
  have hc16 : (0:ℝ) < (4 + (-4 * h)) := by linarith [hb.1,hb.2]
  have hc17 : (0:ℝ) < (-7 + (23 * h)) := by linarith [hb.1,hb.2]
  have hc18 : (0:ℝ) < (-3 + (9 * h)) := by linarith [hb.1,hb.2]
  have hc19 : (0:ℝ) < (29 + (-70 * h)) := by linarith [hb.1,hb.2]
  have hc20 : (0:ℝ) < (10 + (-23 * h)) := by linarith [hb.1,hb.2]
  have hc21 : (0:ℝ) < (22 + (-50 * h)) := by linarith [hb.1,hb.2]
  have hc22 : (0:ℝ) < (13 + (-25 * h)) := by linarith [hb.1,hb.2]
  have hc23 : (0:ℝ) < (-2 + (7 * h)) := by linarith [hb.1,hb.2]
  have hc24 : (0:ℝ) < (5 + (-10 * h)) := by linarith [hb.1,hb.2]
  have hc25 : (0:ℝ) < (2 + h) := by linarith [hb.1,hb.2]
  have hc26 : (0:ℝ) < (-5 + (17 * h)) := by linarith [hb.1,hb.2]
  have hc27 : (0:ℝ) < (-2 + (6 * h)) := by linarith [hb.1,hb.2]
  have hc28 : (0:ℝ) < (-1 + (3 * h)) := by linarith [hb.1,hb.2]
  have hc29 : (0:ℝ) < (-2 + (6 * h)) := by linarith [hb.1,hb.2]
  have hc30 : (0:ℝ) < (-1 + (3 * h)) := by linarith [hb.1,hb.2]
  positivity

theorem g3_zero_iff (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    g3 t p q r = 0 ↔ (t = 0 ∧ p = 0 ∧ (q = 0 ∨ r = 0)) := by
  constructor
  · intro hz
    have hb := h_bounds
    have hbound := g3_pure_bound t p q r ht hp hq hr
    have hc0 : (0:ℝ) < (56 + (-144 * h)) := by linarith [hb.1,hb.2]
    have hn0 : 0 ≤ (56 + (-144 * h))*t^4 := by positivity
    have hc1 : (0:ℝ) < (12 + (-30 * h)) := by linarith [hb.1,hb.2]
    have hn1 : 0 ≤ (12 + (-30 * h))*p^4 := by positivity
    have he0 : t = 0 := by
      have he : (56 + (-144 * h))*t^4 = 0 := by rw [hz] at hbound; linarith
      have hpow : t^4 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc0)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he1 : p = 0 := by
      have he : (12 + (-30 * h))*p^4 = 0 := by rw [hz] at hbound; linarith
      have hpow : p^4 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc1)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have hid : g3 0 0 q r = h^2*q*(q+r)^2*r := by
      unfold g3
      linear_combination (-q*(q+r)^2*(2*q+r))*h_quadratic
    have hzqr : h^2*q*(q+r)^2*r = 0 := by simpa [he0,he1,hid] using hz
    refine ⟨he0,he1,?_⟩
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      by_contra hr0
      have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hh : 0 < h := h_pos
      have hv : 0 < h^2*q*(q+r)^2*r := by positivity
      linarith
  · rintro ⟨ht,hp,hqr⟩
    rcases hqr with hq0 | hr0
    · subst t; subst p; subst q; unfold g3; ring
    · subst t; subst p; subst r; unfold g3; linear_combination (-2*q^4)*h_quadratic

#print axioms g3_zero_iff

theorem g4_pure_bound (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ g4 t p q r - ((-4 + (12 * h))*(t ^ 2) + (-2 + (6 * h))*(p ^ 2) + (2 * h)*(q ^ 2)) := by
  have hi : g4 t p q r - ((-4 + (12 * h))*(t ^ 2) + (-2 + (6 * h))*(p ^ 2) + (2 * h)*(q ^ 2)) = (-6 + (18 * h))*(p * t) + (-4 + (12 * h))*(q * t) + (-2 + (6 * h))*(r * t) + (-2 + (8 * h))*(p * q) + (-1 + (4 * h))*(p * r) + (2 * h)*(q * r) := by
    rw [g4_expansion]
    ring
  rw [hi]
  have hb := h_bounds
  have hc0 : (0:ℝ) < (-6 + (18 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < (-4 + (12 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < (-2 + (6 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < (-2 + (8 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < (-1 + (4 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < (2 * h) := by linarith [hb.1,hb.2]
  positivity

theorem g4_zero_iff (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    g4 t p q r = 0 ↔ (t = 0 ∧ p = 0 ∧ q = 0) := by
  constructor
  · intro hz
    have hb := h_bounds
    have hbound := g4_pure_bound t p q r ht hp hq hr
    have hc0 : (0:ℝ) < (-4 + (12 * h)) := by linarith [hb.1,hb.2]
    have hn0 : 0 ≤ (-4 + (12 * h))*t^2 := by positivity
    have hc1 : (0:ℝ) < (-2 + (6 * h)) := by linarith [hb.1,hb.2]
    have hn1 : 0 ≤ (-2 + (6 * h))*p^2 := by positivity
    have hc2 : (0:ℝ) < (2 * h) := by linarith [hb.1,hb.2]
    have hn2 : 0 ≤ (2 * h)*q^2 := by positivity
    have he0 : t = 0 := by
      have he : (-4 + (12 * h))*t^2 = 0 := by rw [hz] at hbound; linarith
      have hpow : t^2 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc0)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he1 : p = 0 := by
      have he : (-2 + (6 * h))*p^2 = 0 := by rw [hz] at hbound; linarith
      have hpow : p^2 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc1)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    have he2 : q = 0 := by
      have he : (2 * h)*q^2 = 0 := by rw [hz] at hbound; linarith
      have hpow : q^2 = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc2)
      exact (pow_eq_zero_iff (by norm_num)).mp hpow
    exact ⟨he0,he1,he2⟩
  · rintro ⟨ht,hp,hq⟩
    subst t; subst p; subst q; unfold g4; ring

#print axioms g4_zero_iff

def nonemptySupportFaces : Finset (Finset (Fin 4)) := Finset.univ.powerset.erase ∅

theorem support_face_count : nonemptySupportFaces.card = 15 := by decide

#print axioms support_face_count

end PriceOfChoosingTwo
