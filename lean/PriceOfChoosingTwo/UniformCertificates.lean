import PriceOfChoosingTwo.Certificates

namespace PriceOfChoosingTwo
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable def uniformK : ℝ := 1/10000

theorem uniformK_pos : 0 < uniformK := by norm_num [uniformK]

theorem g0_uniform_lower (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    uniformK * ((p + q + r + t) ^ 2) ≤ g0 t p q r := by
  have hid : g0 t p q r - uniformK * ((p + q + r + t) ^ 2) = ((39999/10000:ℝ) + (-6 * h))*(t ^ 2) + ((34999/5000:ℝ) + (-9 * h))*(p * t) + ((29999/5000:ℝ) + (-6 * h))*(q * t) + ((24999/5000:ℝ) + (-3 * h))*(r * t) + ((29999/10000:ℝ) + (-3 * h))*(p ^ 2) + ((24999/5000:ℝ) + (-4 * h))*(p * q) + ((19999/5000:ℝ) + (-2 * h))*(p * r) + ((19999/10000:ℝ) + (-1 * h))*(q ^ 2) + ((14999/5000:ℝ) + (-1 * h))*(q * r) + (9999/10000:ℝ)*(r ^ 2) := by
    rw [g0_expansion]
    unfold uniformK
    ring
  have hb := h_bounds
  have hc0 : (0:ℝ) < ((39999/10000:ℝ) + (-6 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < ((34999/5000:ℝ) + (-9 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < ((29999/5000:ℝ) + (-6 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < ((24999/5000:ℝ) + (-3 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < ((29999/10000:ℝ) + (-3 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < ((24999/5000:ℝ) + (-4 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < ((19999/5000:ℝ) + (-2 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < ((19999/10000:ℝ) + (-1 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < ((14999/5000:ℝ) + (-1 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < (9999/10000:ℝ) := by linarith [hb.1,hb.2]
  have hnon : 0 ≤ g0 t p q r - uniformK * ((p + q + r + t) ^ 2) := by
    rw [hid]
    positivity
  linarith

#print axioms g0_uniform_lower

theorem feasibility_uniform_lower (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    uniformK * (((p + q + r + t) ^ 2) * (p + q + t)) ≤ feasibility t p q r := by
  have hid : feasibility t p q r - uniformK * (((p + q + r + t) ^ 2) * (p + q + t)) = (t * (((3/10000:ℝ) * (t ^ 2)) + ((((-1 * r) + (2 * t)) ^ 2) * ((-1/10000:ℝ) + (h ^ 2))) + (r * t * ((-5003/5000:ℝ) + (8 * (h ^ 2)))))) + (((-70003/10000:ℝ) + (24 * h))*(p * (t ^ 2)) + ((-60003/10000:ℝ) + (18 * h))*(q * (t ^ 2)) + ((-30003/10000:ℝ) + (15 * h))*(t * (p ^ 2)) + ((-25003/5000:ℝ) + (23 * h))*(p * q * t) + ((-10001/2500:ℝ) + (16 * h))*(p * r * t) + ((-20003/10000:ℝ) + (8 * h))*(t * (q ^ 2)) + ((-7501/2500:ℝ) + (11 * h))*(q * r * t) + ((-1/10000:ℝ) + (3 * h))*(p ^ 3) + ((-3/10000:ℝ) + (7 * h))*(q * (p ^ 2)) + ((-1/5000:ℝ) + (5 * h))*(r * (p ^ 2)) + ((-3/10000:ℝ) + (5 * h))*(p * (q ^ 2)) + ((-1/2500:ℝ) + (7 * h))*(p * q * r) + ((-1/10000:ℝ) + (2 * h))*(p * (r ^ 2)) + ((-1/10000:ℝ) + h)*(q ^ 3) + ((-1/5000:ℝ) + (2 * h))*(r * (q ^ 2)) + ((-1/10000:ℝ) + h)*(q * (r ^ 2))) := by
    rw [feasibility_expansion]
    unfold uniformK
    ring
  have hb := h_bounds
  have hc0 : (0:ℝ) < ((-70003/10000:ℝ) + (24 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < ((-60003/10000:ℝ) + (18 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < ((-30003/10000:ℝ) + (15 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < ((-25003/5000:ℝ) + (23 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < ((-10001/2500:ℝ) + (16 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < ((-20003/10000:ℝ) + (8 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < ((-7501/2500:ℝ) + (11 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < ((-1/10000:ℝ) + (3 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < ((-3/10000:ℝ) + (7 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < ((-1/5000:ℝ) + (5 * h)) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < ((-3/10000:ℝ) + (5 * h)) := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < ((-1/2500:ℝ) + (7 * h)) := by linarith [hb.1,hb.2]
  have hc12 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc13 : (0:ℝ) < ((-1/10000:ℝ) + h) := by linarith [hb.1,hb.2]
  have hc14 : (0:ℝ) < ((-1/5000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc15 : (0:ℝ) < ((-1/10000:ℝ) + h) := by linarith [hb.1,hb.2]
  have hh : 0 < ((-1/10000:ℝ) + (h ^ 2)) := by nlinarith [h_quadratic,hb.1,hb.2]
  have hh2 : 0 < ((-5003/5000:ℝ) + (8 * (h ^ 2))) := by nlinarith [h_quadratic,hb.1,hb.2]
  have hnon : 0 ≤ feasibility t p q r - uniformK * (((p + q + r + t) ^ 2) * (p + q + t)) := by
    rw [hid]
    positivity
  linarith

#print axioms feasibility_uniform_lower

theorem g1_uniform_lower (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    uniformK * ((p + t) * (p + q + t) * (p + q + r + t)) ≤ g1 t p q r := by
  have hid : g1 t p q r - uniformK * ((p + t) * (p + q + t) * (p + q + r + t)) = ((-40001/10000:ℝ) + (12 * h))*(t ^ 3) + ((-70003/10000:ℝ) + (24 * h))*(p * (t ^ 2)) + ((-10001/5000:ℝ) + (12 * h))*(q * (t ^ 2)) + ((-10001/10000:ℝ) + (6 * h))*(r * (t ^ 2)) + ((-30003/10000:ℝ) + (15 * h))*(t * (p ^ 2)) + ((-5001/2500:ℝ) + (14 * h))*(p * q * t) + ((-5001/5000:ℝ) + (7 * h))*(p * r * t) + ((-1/10000:ℝ) + (2 * h))*(t * (q ^ 2)) + ((-1/10000:ℝ) + (2 * h))*(q * r * t) + ((-1/10000:ℝ) + (3 * h))*(p ^ 3) + ((-1/5000:ℝ) + (4 * h))*(q * (p ^ 2)) + ((-1/10000:ℝ) + (2 * h))*(r * (p ^ 2)) + ((-1/10000:ℝ) + h)*(p * (q ^ 2)) + ((-1/10000:ℝ) + h)*(p * q * r) := by
    rw [g1_expansion]
    unfold uniformK
    ring
  have hb := h_bounds
  have hc0 : (0:ℝ) < ((-40001/10000:ℝ) + (12 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < ((-70003/10000:ℝ) + (24 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < ((-10001/5000:ℝ) + (12 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < ((-10001/10000:ℝ) + (6 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < ((-30003/10000:ℝ) + (15 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < ((-5001/2500:ℝ) + (14 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < ((-5001/5000:ℝ) + (7 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < ((-1/10000:ℝ) + (3 * h)) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < ((-1/5000:ℝ) + (4 * h)) := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc12 : (0:ℝ) < ((-1/10000:ℝ) + h) := by linarith [hb.1,hb.2]
  have hc13 : (0:ℝ) < ((-1/10000:ℝ) + h) := by linarith [hb.1,hb.2]
  have hnon : 0 ≤ g1 t p q r - uniformK * ((p + t) * (p + q + t) * (p + q + r + t)) := by
    rw [hid]
    positivity
  linarith

#print axioms g1_uniform_lower

theorem g2_uniform_lower (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    uniformK * (((p + q + t) ^ 2) * ((p + q + r + t) ^ 2)) ≤ g2 t p q r := by
  have hid : g2 t p q r - uniformK * (((p + q + t) ^ 2) * ((p + q + r + t) ^ 2)) = ((279999/10000:ℝ) + (-72 * h))*(t ^ 4) + ((204999/2500:ℝ) + (-210 * h))*(p * (t ^ 3)) + ((139999/2500:ℝ) + (-144 * h))*(q * (t ^ 3)) + ((129999/5000:ℝ) + (-66 * h))*(r * (t ^ 3)) + ((429997/5000:ℝ) + (-219 * h))*((p ^ 2) * (t ^ 2)) + ((292497/2500:ℝ) + (-300 * h))*(p * q * (t ^ 2)) + ((274997/5000:ℝ) + (-138 * h))*(p * r * (t ^ 2)) + ((189997/5000:ℝ) + (-96 * h))*((q ^ 2) * (t ^ 2)) + ((184997/5000:ℝ) + (-90 * h))*(q * r * (t ^ 2)) + ((69999/10000:ℝ) + (-15 * h))*((r ^ 2) * (t ^ 2)) + ((94999/2500:ℝ) + (-96 * h))*(t * (p ^ 3)) + ((192497/2500:ℝ) + (-197 * h))*(q * t * (p ^ 2)) + ((184997/5000:ℝ) + (-91 * h))*(r * t * (p ^ 2)) + ((122497/2500:ℝ) + (-125 * h))*(p * t * (q ^ 2)) + ((119997/2500:ℝ) + (-118 * h))*(p * q * r * t) + ((44999/5000:ℝ) + (-19 * h))*(p * t * (r ^ 2)) + ((24999/2500:ℝ) + (-24 * h))*(t * (q ^ 3)) + ((74997/5000:ℝ) + (-35 * h))*(r * t * (q ^ 2)) + ((24999/5000:ℝ) + (-11 * h))*(q * t * (r ^ 2)) + ((59999/10000:ℝ) + (-15 * h))*(p ^ 4) + ((39999/2500:ℝ) + (-41 * h))*(q * (p ^ 3)) + ((39999/5000:ℝ) + (-19 * h))*(r * (p ^ 3)) + ((74997/5000:ℝ) + (-39 * h))*((p ^ 2) * (q ^ 2)) + ((74997/5000:ℝ) + (-37 * h))*(q * r * (p ^ 2)) + ((29999/10000:ℝ) + (-6 * h))*((p ^ 2) * (r ^ 2)) + ((14999/2500:ℝ) + (-15 * h))*(p * (q ^ 3)) + ((44997/5000:ℝ) + (-22 * h))*(p * r * (q ^ 2)) + ((14999/5000:ℝ) + (-7 * h))*(p * q * (r ^ 2)) + ((9999/10000:ℝ) + (-2 * h))*(q ^ 4) + ((9999/5000:ℝ) + (-4 * h))*(r * (q ^ 3)) + ((9999/10000:ℝ) + (-2 * h))*((q ^ 2) * (r ^ 2)) := by
    rw [g2_expansion]
    unfold uniformK
    ring
  have hb := h_bounds
  have hc0 : (0:ℝ) < ((279999/10000:ℝ) + (-72 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < ((204999/2500:ℝ) + (-210 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < ((139999/2500:ℝ) + (-144 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < ((129999/5000:ℝ) + (-66 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < ((429997/5000:ℝ) + (-219 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < ((292497/2500:ℝ) + (-300 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < ((274997/5000:ℝ) + (-138 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < ((189997/5000:ℝ) + (-96 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < ((184997/5000:ℝ) + (-90 * h)) := by linarith [hb.1,hb.2]
  have hc9 : (0:ℝ) < ((69999/10000:ℝ) + (-15 * h)) := by linarith [hb.1,hb.2]
  have hc10 : (0:ℝ) < ((94999/2500:ℝ) + (-96 * h)) := by linarith [hb.1,hb.2]
  have hc11 : (0:ℝ) < ((192497/2500:ℝ) + (-197 * h)) := by linarith [hb.1,hb.2]
  have hc12 : (0:ℝ) < ((184997/5000:ℝ) + (-91 * h)) := by linarith [hb.1,hb.2]
  have hc13 : (0:ℝ) < ((122497/2500:ℝ) + (-125 * h)) := by linarith [hb.1,hb.2]
  have hc14 : (0:ℝ) < ((119997/2500:ℝ) + (-118 * h)) := by linarith [hb.1,hb.2]
  have hc15 : (0:ℝ) < ((44999/5000:ℝ) + (-19 * h)) := by linarith [hb.1,hb.2]
  have hc16 : (0:ℝ) < ((24999/2500:ℝ) + (-24 * h)) := by linarith [hb.1,hb.2]
  have hc17 : (0:ℝ) < ((74997/5000:ℝ) + (-35 * h)) := by linarith [hb.1,hb.2]
  have hc18 : (0:ℝ) < ((24999/5000:ℝ) + (-11 * h)) := by linarith [hb.1,hb.2]
  have hc19 : (0:ℝ) < ((59999/10000:ℝ) + (-15 * h)) := by linarith [hb.1,hb.2]
  have hc20 : (0:ℝ) < ((39999/2500:ℝ) + (-41 * h)) := by linarith [hb.1,hb.2]
  have hc21 : (0:ℝ) < ((39999/5000:ℝ) + (-19 * h)) := by linarith [hb.1,hb.2]
  have hc22 : (0:ℝ) < ((74997/5000:ℝ) + (-39 * h)) := by linarith [hb.1,hb.2]
  have hc23 : (0:ℝ) < ((74997/5000:ℝ) + (-37 * h)) := by linarith [hb.1,hb.2]
  have hc24 : (0:ℝ) < ((29999/10000:ℝ) + (-6 * h)) := by linarith [hb.1,hb.2]
  have hc25 : (0:ℝ) < ((14999/2500:ℝ) + (-15 * h)) := by linarith [hb.1,hb.2]
  have hc26 : (0:ℝ) < ((44997/5000:ℝ) + (-22 * h)) := by linarith [hb.1,hb.2]
  have hc27 : (0:ℝ) < ((14999/5000:ℝ) + (-7 * h)) := by linarith [hb.1,hb.2]
  have hc28 : (0:ℝ) < ((9999/10000:ℝ) + (-2 * h)) := by linarith [hb.1,hb.2]
  have hc29 : (0:ℝ) < ((9999/5000:ℝ) + (-4 * h)) := by linarith [hb.1,hb.2]
  have hc30 : (0:ℝ) < ((9999/10000:ℝ) + (-2 * h)) := by linarith [hb.1,hb.2]
  have hnon : 0 ≤ g2 t p q r - uniformK * (((p + q + t) ^ 2) * ((p + q + r + t) ^ 2)) := by
    rw [hid]
    positivity
  linarith

#print axioms g2_uniform_lower

theorem g4_uniform_lower (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    uniformK * ((p + q + t) * (p + q + r + t)) ≤ g4 t p q r := by
  have hid : g4 t p q r - uniformK * ((p + q + t) * (p + q + r + t)) = ((-40001/10000:ℝ) + (12 * h))*(t ^ 2) + ((-30001/5000:ℝ) + (18 * h))*(p * t) + ((-20001/5000:ℝ) + (12 * h))*(q * t) + ((-20001/10000:ℝ) + (6 * h))*(r * t) + ((-20001/10000:ℝ) + (6 * h))*(p ^ 2) + ((-10001/5000:ℝ) + (8 * h))*(p * q) + ((-10001/10000:ℝ) + (4 * h))*(p * r) + ((-1/10000:ℝ) + (2 * h))*(q ^ 2) + ((-1/10000:ℝ) + (2 * h))*(q * r) := by
    rw [g4_expansion]
    unfold uniformK
    ring
  have hb := h_bounds
  have hc0 : (0:ℝ) < ((-40001/10000:ℝ) + (12 * h)) := by linarith [hb.1,hb.2]
  have hc1 : (0:ℝ) < ((-30001/5000:ℝ) + (18 * h)) := by linarith [hb.1,hb.2]
  have hc2 : (0:ℝ) < ((-20001/5000:ℝ) + (12 * h)) := by linarith [hb.1,hb.2]
  have hc3 : (0:ℝ) < ((-20001/10000:ℝ) + (6 * h)) := by linarith [hb.1,hb.2]
  have hc4 : (0:ℝ) < ((-20001/10000:ℝ) + (6 * h)) := by linarith [hb.1,hb.2]
  have hc5 : (0:ℝ) < ((-10001/5000:ℝ) + (8 * h)) := by linarith [hb.1,hb.2]
  have hc6 : (0:ℝ) < ((-10001/10000:ℝ) + (4 * h)) := by linarith [hb.1,hb.2]
  have hc7 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hc8 : (0:ℝ) < ((-1/10000:ℝ) + (2 * h)) := by linarith [hb.1,hb.2]
  have hnon : 0 ≤ g4 t p q r - uniformK * ((p + q + t) * (p + q + r + t)) := by
    rw [hid]
    positivity
  linarith

#print axioms g4_uniform_lower

theorem feasibility_closed_positive (t p q r : ℝ) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hc : 0 < t+p+q) : 0 < feasibility t p q r := by
  have hbound := feasibility_uniform_lower t p q r ht hp hq hr
  have hk := uniformK_pos
  have hd : 0 < t+p+q+r := by linarith
  have hh : 0 < uniformK*(t+p+q)*(t+p+q+r)^2 := by positivity
  nlinarith only [hbound,hh]

#print axioms feasibility_closed_positive

end PriceOfChoosingTwo
