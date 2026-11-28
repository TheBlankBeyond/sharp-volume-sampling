import PriceOfChoosingTwo.MatrixBridge
import PriceOfChoosingTwo.FaceLoci
import PriceOfChoosingTwo.Homogeneity
import PriceOfChoosingTwo.RealizedPayoffs
import PriceOfChoosingTwo.UniformCertificates
import PriceOfChoosingTwo.SpectralSufficiency

/-! Concrete compact-chart ingredients for frozen C08 necessity. Every
theorem below states its actual scope. No theorem of spectral necessity is
introduced as an assumption, and no conditional compactness lemma is called
a proof of the original sequence statement. -/
namespace PriceOfChoosingTwo
noncomputable section

set_option maxHeartbeats 2000000

def chartS (A B C : ℝ) : ℝ := 1 + C * (1 + B + A * B)
def chartT (A B C : ℝ) : ℝ := 1 + B + A * B + C * (B + A * B + A * B ^ 2)
def chartD (A B C : ℝ) : ℝ := chartS A B C - h * C * chartT A B C

/-- The polynomial extension of G3/C, including the entire C=0 face. -/
def chartG3 (A B C : ℝ) : ℝ :=
  ((2 * h - 1) * chartT A B C + B * C * (A * B + 1)) * chartD A B C +
    (1 - B * C) * h * chartT A B C

def chartF (A B C : ℝ) : ℝ :=
  h * chartT A B C * (A * B * C + 1) - A * B * chartS A B C
def chartG1 (A B C : ℝ) : ℝ :=
  h * chartT A B C * (A + 1) - A * B * chartS A B C
def chartG2 (A B C : ℝ) : ℝ :=
  h * chartT A B C * (A * B + 2 * B + 1 + B * C * (A * B + 1)) -
    B * (A * B + 1) * chartS A B C - h ^ 2 * chartT A B C ^ 2
def chartG4 (A B C : ℝ) : ℝ :=
  2 * h * chartT A B C - B * (A + 1) * (C + 1)

def chartU0 (A B C : ℝ) : ℝ := h * chartT A B C / chartD A B C
def chartBaseU (A B C : ℝ) : ℝ := min 1 (chartU0 A B C)
def chartV (A B U : ℝ) : ℝ := A * B + 1 - U
def chartE (A B C U : ℝ) : ℝ :=
  A * B * C + B + 1 + A * B + (B * C - 1) * U
def chartZ1 (A B C U : ℝ) : ℝ :=
  3 * chartS A B C * U / (chartT A B C * (1 + C * U))
def chartZ2 (A B C U : ℝ) : ℝ :=
  3 * chartS A B C * B * chartV A B U /
    (chartT A B C * (B + chartV A B U))
def chartZc (A B C U : ℝ) : ℝ := 3 * chartE A B C U / (2 * chartT A B C)

theorem compact_chart_extended_identities (A B C : ℝ) :
    feasibility (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) =
      C * chartF A B C ∧
    g1 (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) =
      B * C ^ 2 * chartG1 A B C ∧
    g2 (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) =
      C ^ 2 * chartG2 A B C ∧
    g4 (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) =
      C * chartG4 A B C := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [feasibility, g1, g2, g4, chartF, chartG1, chartG2, chartG4, chartS, chartT] <;> ring

theorem compact_chart_reciprocal_interfaces (A B C U : ℝ)
    (hC : C ≠ 0) (hB : B ≠ 0) (hU : U ≠ 0) (hV : chartV A B U ≠ 0)
    (hT : chartT A B C ≠ 0) (hS : chartS A B C ≠ 0)
    (h1 : 1 + C * U ≠ 0) (h2 : B + chartV A B U ≠ 0)
    (hE : chartE A B C U ≠ 0) :
    (3 * chartS A B C / (C * chartT A B C)) / (1 + 1 / (C * U)) = chartZ1 A B C U ∧
    (3 * chartS A B C / (C * chartT A B C)) /
      (1 / (B * C) + 1 / (C * chartV A B U)) = chartZ2 A B C U ∧
    (3 * chartS A B C / (C * chartT A B C)) /
      (2 * chartS A B C / (C * chartE A B C U)) = chartZc A B C U := by
  dsimp [chartZ1, chartZ2, chartZc]
  have h1' : C * U + 1 ≠ 0 := by simpa only [add_comm] using h1
  have h2' : chartV A B U + B ≠ 0 := by simpa only [add_comm] using h2
  refine ⟨?_, ?_, ?_⟩ <;>
    field_simp [hC, hB, hU, hV, hT, hS, h1, h2, h1', h2', hE] <;> ring

theorem compact_chart_gap_interfaces (A B C : ℝ) (hD : chartD A B C ≠ 0) :
    chartD A B C * (chartU0 A B C - A * B) = chartF A B C ∧
    chartD A B C * (h * chartT A B C *
      (B + chartV A B (chartU0 A B C)) - chartS A B C * B * chartV A B (chartU0 A B C)) =
      chartS A B C * chartG2 A B C ∧
    chartD A B C * (2 * h * chartT A B C - chartE A B C (chartU0 A B C)) =
      chartG3 A B C ∧
    h * chartT A B C * (B + chartV A B 1) - chartS A B C * B * chartV A B 1 =
      B * chartG1 A B C ∧
    2 * h * chartT A B C - chartE A B C 1 = chartG4 A B C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [chartU0, chartF, chartG1, chartG2, chartG3, chartG4, chartV, chartE] <;>
    field_simp <;> dsimp [chartD, chartS, chartT] <;> ring

theorem compact_chart_basic (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    1 ≤ chartS A B C ∧ 1 ≤ chartT A B C ∧
    0 ≤ A * B * C ∧ A * B * C ≤ B * C ∧ B * C ≤ C ∧ C ≤ 1 := by
  have hAB := mul_nonneg hA hB
  have hABC := mul_nonneg hAB hC
  have hBC := mul_nonneg hB hC
  have hfirst := mul_le_mul_of_nonneg_right hA1 hB
  have hsecond := mul_le_mul_of_nonneg_right hfirst hC
  have hthird := mul_le_mul_of_nonneg_right hB1 hC
  refine ⟨?_, ?_, hABC, ?_, ?_, hC1⟩
  · unfold chartS
    have hh : 0 ≤ C * (1 + B + A * B) := by positivity
    linarith
  · unfold chartT
    have hh : 0 ≤ C * (B + A * B + A * B ^ 2) := by positivity
    linarith
  · simpa only [one_mul] using hsecond
  · simpa only [one_mul] using hthird

theorem compact_chart_spectral_identities (A B C : ℝ) :
    sum4 (A * B * C) (B * C) C 1 = chartS A B C ∧
    e2four (A * B * C) (B * C) C 1 = C * chartT A B C := by
  constructor <;> dsimp [sum4, e2four, chartS, chartT] <;> ring

theorem compact_chart_denominator_positive (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) : 0 < chartD A B C := by
  obtain ⟨hS, _, ha, hab, hbc, hc1⟩ := compact_chart_basic A B C hA hA1 hB hB1 hC hC1
  have hb : 0 ≤ B * C := mul_nonneg hB hC
  have ha1 : A * B * C ≤ 1 := le_trans hab (le_trans hbc hc1)
  have hb1 : B * C ≤ 1 := le_trans hbc hc1
  have h1 : A * B * C * (B * C) ≤ A * B * C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 ha
  have h2 : A * B * C * C ≤ C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 hC
  have h3 : B * C * C ≤ B * C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc1 hb
  have hbound : C * chartT A B C ≤ 2 * chartS A B C := by
    obtain ⟨hs, hp⟩ := compact_chart_spectral_identities A B C
    dsimp [e2four, sum4] at hs hp
    nlinarith only [h1, h2, h3, hs, hp]
  have hh : 0 < 1 - 2 * h := by have hb := h_bounds; linarith
  have hp := mul_nonneg h_pos.le (sub_nonneg.mpr hbound)
  have hprod := mul_pos hh (show 0 < chartS A B C by linarith)
  unfold chartD
  nlinarith only [hp, hprod]

theorem compact_chart_uniform_bounds (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    chartS A B C ≤ 4 ∧ chartT A B C ≤ 6 ∧
    chartT A B C ≤ 1 + 5 * B ∧ 1 ≤ chartD A B C ∧ chartD A B C ≤ 4 := by
  obtain ⟨hS, hT, _, _, _, _⟩ := compact_chart_basic A B C hA hA1 hB hB1 hC hC1
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hABb : A * B ≤ B := by nlinarith only [mul_nonneg (sub_nonneg.mpr hA1) hB]
  have hBsq : B ^ 2 ≤ B := by nlinarith only [mul_nonneg hB (sub_nonneg.mpr hB1)]
  have hABsq : A * B ^ 2 ≤ B := by
    have hh := mul_nonneg (sub_nonneg.mpr hA1) (sq_nonneg B)
    nlinarith only [hh, hBsq]
  have hCmult := mul_nonneg (sub_nonneg.mpr hC1)
    (show 0 ≤ B + A * B + A * B ^ 2 by positivity)
  have hT5 : chartT A B C ≤ 1 + 5 * B := by
    dsimp [chartT]
    nlinarith only [hCmult, hABb, hABsq]
  have hSmult := mul_nonneg (sub_nonneg.mpr hC1)
    (show 0 ≤ 1 + B + A * B by positivity)
  have hS4 : chartS A B C ≤ 4 := by
    dsimp [chartS]
    nlinarith only [hSmult, hABb, hB1]
  have hTtwice : chartT A B C ≤ 2 * (1 + B + A * B) := by
    dsimp [chartT]
    nlinarith only [hCmult, hABsq, hB1]
  have hh : 0 ≤ 1 - 2 * h := by have hh := h_bounds; linarith
  have hpos := mul_nonneg hh (show 0 ≤ 1 + B + A * B by positivity)
  have hmono := mul_nonneg h_pos.le (sub_nonneg.mpr hTtwice)
  have hbase : 0 ≤ 1 + B + A * B - h * chartT A B C := by nlinarith only [hpos, hmono]
  have hmul := mul_nonneg hC hbase
  have hD1 : 1 ≤ chartD A B C := by dsimp [chartD, chartS]; nlinarith only [hmul]
  have hD4 : chartD A B C ≤ 4 := by
    have hh := mul_nonneg (mul_nonneg h_pos.le hC) (show 0 ≤ chartT A B C by linarith)
    dsimp [chartD]
    linarith only [hh, hS4]
  exact ⟨hS4, by linarith only [hT5, hB1], hT5, hD1, hD4⟩

theorem compact_chart_g3_identity (A B C : ℝ) :
    g3 (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) =
      C * chartG3 A B C := by
  unfold g3 chartG3 chartD chartS chartT
  ring

theorem compact_chart_g3_at_zero (A B : ℝ) :
    chartG3 A B 0 = h ^ 2 * (1 + B + A * B) := by
  unfold chartG3 chartD chartS chartT
  linear_combination -(1 + B + A * B) * h_quadratic

/-- Exact boundary zero locus, including the multiscale C=0 face that cannot
be discarded merely by normalizing inverse eigenvalues by their maximum. -/
theorem compact_chart_g3_zero_iff (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    chartG3 A B C = 0 ↔ B = 0 ∧ C = 1 := by
  have ht : 0 ≤ A * B * C := by positivity
  have hp : 0 ≤ (1 - A) * B * C := by positivity
  have hq : 0 ≤ (1 - B) * C := by positivity
  have hr : 0 ≤ 1 - C := sub_nonneg.mpr hC1
  constructor
  · intro hz
    by_cases hc0 : C = 0
    · rw [hc0, compact_chart_g3_at_zero] at hz
      have hh : 0 < h ^ 2 * (1 + B + A * B) := by have hhp := h_pos; positivity
      linarith
    · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hc0)
      have hzero : g3 (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C) = 0 := by
        rw [compact_chart_g3_identity, hz, mul_zero]
      obtain ⟨ht0, hp0, hqr⟩ := (g3_zero_iff _ _ _ _ ht hp hq hr).mp hzero
      have hBC : B * C = 0 := by nlinarith only [ht0, hp0]
      have hB0 : B = 0 := (mul_eq_zero.mp hBC).resolve_right hc0
      refine ⟨hB0, ?_⟩
      rcases hqr with hq0 | hr0
      · rw [hB0] at hq0
        norm_num at hq0
        exact False.elim (hc0 hq0)
      · linarith only [hr0]
  · rintro ⟨rfl, rfl⟩
    unfold chartG3 chartD chartS chartT
    linear_combination -2 * h_quadratic

theorem compact_chart_g3_nonnegative (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) : 0 ≤ chartG3 A B C := by
  by_cases hc0 : C = 0
  · rw [hc0, compact_chart_g3_at_zero]
    positivity
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hc0)
    have ht : 0 ≤ A * B * C := by positivity
    have hp : 0 ≤ (1 - A) * B * C := by positivity
    have hq : 0 ≤ (1 - B) * C := by positivity
    have hr : 0 ≤ 1 - C := sub_nonneg.mpr hC1
    have hb := h_bounds
    have hct : 0 ≤ 56 - 144 * h := by linarith
    have hcp : 0 ≤ 12 - 30 * h := by linarith
    have hbound := g3_pure_bound _ _ _ _ ht hp hq hr
    have h1 := mul_nonneg hct (pow_nonneg ht 4)
    have h2 := mul_nonneg hcp (pow_nonneg hp 4)
    rw [compact_chart_g3_identity] at hbound
    nlinarith only [hbound, h1, h2, hCp]

theorem compact_chart_g3_positive_iff (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    0 < chartG3 A B C ↔ ¬ (B = 0 ∧ C = 1) := by
  have hn := compact_chart_g3_nonnegative A B C hA hA1 hB hB1 hC hC1
  have hz := compact_chart_g3_zero_iff A B C hA hA1 hB hB1 hC hC1
  constructor
  · intro hh hh0
    rw [hz.mpr hh0] at hh
    exact lt_irrefl 0 hh
  · intro hh
    exact lt_of_le_of_ne hn (Ne.symm (fun hzero => hh (hz.mp hzero)))

/-- The r-cubic terms prevent loss at the entire C=0 face. -/
theorem g3_r_cubic_bound (t p q r : ℝ)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    h ^ 2 * (t + p + q) * r ^ 3 ≤ g3 t p q r := by
  have hi : g3 t p q r - h ^ 2 * (t + p + q) * r ^ 3 = ((56 + (-144 * h)) * (t ^ 4)) + 0 + ((-2 + (6 * h)) * ((q ^ 2) * (r ^ 2))) + ((-1 + (3 * h)) * (r * (q ^ 3))) + ((-1 + (3 * h)) * (p * (r ^ 3))) + ((-5 + (17 * h)) * (p * q * (r ^ 2))) + ((2 + h) * (p * r * (q ^ 2))) + ((5 + (-10 * h)) * (p * (q ^ 3))) + ((-2 + (7 * h)) * ((p ^ 2) * (r ^ 2))) + ((13 + (-25 * h)) * (q * r * (p ^ 2))) + ((22 + (-50 * h)) * ((p ^ 2) * (q ^ 2))) + ((10 + (-23 * h)) * (r * (p ^ 3))) + ((29 + (-70 * h)) * (q * (p ^ 3))) + ((12 + (-30 * h)) * (p ^ 4)) + ((-2 + (6 * h)) * (t * (r ^ 3))) + ((-7 + (23 * h)) * (q * t * (r ^ 2))) + ((4 + (-4 * h)) * (r * t * (q ^ 2))) + ((8 + (-18 * h)) * (t * (q ^ 3))) + ((-4 + (16 * h)) * (p * t * (r ^ 2))) + ((45 + (-95 * h)) * (p * q * r * t)) + ((70 + (-166 * h)) * (p * t * (q ^ 2))) + ((51 + (-119 * h)) * (r * t * (p ^ 2))) + ((138 + (-340 * h)) * (q * t * (p ^ 2))) + ((76 + (-192 * h)) * (t * (p ^ 3))) + ((-1 + (6 * h)) * ((r ^ 2) * (t ^ 2))) + ((37 + (-84 * h)) * (q * r * (t ^ 2))) + ((54 + (-132 * h)) * ((q ^ 2) * (t ^ 2))) + ((81 + (-192 * h)) * (p * r * (t ^ 2))) + ((209 + (-522 * h)) * (p * q * (t ^ 2))) + ((172 + (-438 * h)) * ((p ^ 2) * (t ^ 2))) + ((40 + (-96 * h)) * (r * (t ^ 3))) + ((100 + (-252 * h)) * (q * (t ^ 3))) + ((164 + (-420 * h)) * (p * (t ^ 3))) := by
    rw [g3_expansion]
    linear_combination -(t + p + q) * r ^ 3 * h_quadratic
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
  have hh : 0 ≤ g3 t p q r - h ^ 2 * (t + p + q) * r ^ 3 := by
    rw [hi]
    positivity
  linarith only [hh]

theorem compact_chart_c_gap_bound (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    h ^ 2 * (1 - C) ^ 3 ≤ chartG3 A B C := by
  by_cases hc0 : C = 0
  · rw [hc0, compact_chart_g3_at_zero]
    have hh : 0 ≤ h ^ 2 * (B + A * B) := by positivity
    nlinarith only [hh]
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hc0)
    have hb := g3_r_cubic_bound (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C)
      (by positivity) (by positivity) (by positivity) (sub_nonneg.mpr hC1)
    rw [compact_chart_g3_identity] at hb
    have hid : A * B * C + (1 - A) * B * C + (1 - B) * C = C := by ring
    rw [hid] at hb
    have hh : C * (h ^ 2 * (1 - C) ^ 3) ≤ C * chartG3 A B C := by nlinarith only [hb]
    exact (mul_le_mul_iff_right₀ hCp).mp hh

theorem g3_sum_fourth_bound (t p q r : ℝ)
    (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (t + p) ^ 4 / 16 ≤ g3 t p q r := by
  have hb := h_bounds
  have hct : 0 ≤ (56 - 144 * h) - 1 / 2 := by linarith
  have hcp : 0 ≤ (12 - 30 * h) - 1 / 2 := by linarith
  have h1 := mul_nonneg hct (pow_nonneg ht 4)
  have h2 := mul_nonneg hcp (pow_nonneg hp 4)
  have h3 := mul_nonneg (sq_nonneg (t - p))
    (show 0 ≤ 7 * t ^ 2 + 10 * t * p + 7 * p ^ 2 by positivity)
  have hbound := g3_pure_bound t p q r ht hp hq hr
  nlinarith only [h1, h2, h3, hbound]

theorem compact_chart_b_gap_bound (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) :
    B ^ 4 * C ^ 3 / 16 ≤ chartG3 A B C := by
  by_cases hc0 : C = 0
  · simpa [hc0] using compact_chart_g3_nonnegative A B 0 hA hA1 hB hB1
      (by norm_num) (by norm_num)
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hc0)
    have hb := g3_sum_fourth_bound (A * B * C) ((1 - A) * B * C) ((1 - B) * C) (1 - C)
      (by positivity) (by positivity) (by positivity) (sub_nonneg.mpr hC1)
    rw [compact_chart_g3_identity] at hb
    have hid : A * B * C + (1 - A) * B * C = B * C := by ring
    rw [hid] at hb
    have hh : C * (B ^ 4 * C ^ 3 / 16) ≤ C * chartG3 A B C := by nlinarith only [hb]
    exact (mul_le_mul_iff_right₀ hCp).mp hh

def chartMargin2 (A B C U : ℝ) : ℝ :=
  h * chartT A B C * (B + chartV A B U) - chartS A B C * B * chartV A B U
def chartMargin3 (A B C U : ℝ) : ℝ := 2 * h * chartT A B C - chartE A B C U

theorem quarter_product_bound (D X K : ℝ) (hD : 0 < D) (hD4 : D ≤ 4)
    (hK : 0 ≤ K) (hh : K ≤ D * X) : K / 4 ≤ X := by
  have hX : 0 ≤ X := by
    by_contra hn
    have hXp : X < 0 := lt_of_not_ge hn
    have hm := mul_neg_of_pos_of_neg hD hXp
    linarith only [hm, hK, hh]
  have hm := mul_nonneg (sub_nonneg.mpr hD4) hX
  nlinarith only [hm, hh]

/-- Quantitative protecting-parameter escape from the extremal face. The
certificate lower bounds are explicit inputs here and will be discharged
by the closed-cone polynomial certificates in the final specialization. -/
theorem quantitative_chart_cleared_margins (A B C k delta : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1)
    (hk : 0 < k) (hd : 0 ≤ delta) (hdk : delta ≤ k / 200)
    (hdG : delta ≤ chartG3 A B C / 100)
    (hF : k ≤ chartF A B C) (hG1 : k ≤ chartG1 A B C)
    (hG2 : k ≤ chartG2 A B C) (hG4 : k ≤ chartG4 A B C) :
    ∃ U : ℝ, A * B ≤ U ∧ U ≤ 1 ∧
      delta ≤ h * chartT A B C - chartD A B C * U ∧
      k / 8 ≤ chartMargin2 A B C U ∧
      24 * delta ≤ chartMargin3 A B C U := by
  obtain ⟨hS1, hT1, _, _, _, _⟩ := compact_chart_basic A B C hA hA1 hB hB1 hC hC1
  obtain ⟨hS4, hT6, hT5, hD1, hD4⟩ := compact_chart_uniform_bounds A B C hA hA1 hB hB1 hC hC1
  have hDp : 0 < chartD A B C := by linarith only [hD1]
  have hT : 0 ≤ chartT A B C := by linarith only [hT1]
  have hS : 0 ≤ chartS A B C := by linarith only [hS1]
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hAB1 : A * B ≤ 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hA1) hB
    nlinarith only [hh, hB1]
  obtain ⟨hroom, hm20, hm30, hm21, hm31⟩ := compact_chart_gap_interfaces A B C (ne_of_gt hDp)
  have hgap := quarter_product_bound (chartD A B C) (chartU0 A B C - A * B) k hDp hD4 hk.le
    (by rw [hroom]; exact hF)
  let W := min 1 (chartU0 A B C)
  let U := min 1 (chartU0 A B C - delta)
  have hW0 : W ≤ chartU0 A B C := min_le_right _ _
  have hW1 : W ≤ 1 := min_le_left _ _
  have hU1 : U ≤ 1 := min_le_left _ _
  have hU0 : U ≤ chartU0 A B C - delta := min_le_right _ _
  have hUW : U ≤ W := min_le_min_left 1 (by linarith only [hd])
  have hWU : W - delta ≤ U := by
    apply le_min
    · linarith only [hW1, hd]
    · linarith only [hW0]
  have hUAB : A * B ≤ U := by
    apply le_min hAB1
    linarith only [hgap, hdk, hk]
  have hfirst : delta ≤ h * chartT A B C - chartD A B C * U := by
    have hid : chartD A B C * chartU0 A B C = h * chartT A B C := by
      dsimp [chartU0]
      field_simp
    have hh := mul_nonneg hDp.le (sub_nonneg.mpr hU0)
    have hh2 := mul_nonneg (sub_nonneg.mpr hD1) hd
    nlinarith only [hid, hh, hh2]
  have hG2pos : 0 ≤ chartG2 A B C := by linarith only [hk, hG2]
  have hm2W : k / 4 ≤ chartMargin2 A B C W := by
    by_cases hbranch : 1 ≤ chartU0 A B C
    · have hTbig : chartD A B C ≤ h * chartT A B C := by
        simpa only [one_mul] using (le_div_iff₀ hDp).mp hbranch
      have hhh : 0 ≤ (2 / 5 - h) * chartT A B C := by
        have hh := h_bounds
        apply mul_nonneg (by linarith) hT
      have hBquarter : 1 / 4 ≤ B := by nlinarith only [hTbig, hD1, hhh, hT5]
      have hm := mul_nonneg hB (sub_nonneg.mpr hG1)
      have hm2 := mul_nonneg hk.le (sub_nonneg.mpr hBquarter)
      change k / 4 ≤ chartMargin2 A B C (min 1 (chartU0 A B C))
      rw [min_eq_left hbranch]
      dsimp [chartMargin2]
      rw [hm21]
      nlinarith only [hm, hm2]
    · change k / 4 ≤ chartMargin2 A B C (min 1 (chartU0 A B C))
      rw [min_eq_right (le_of_lt (lt_of_not_ge hbranch))]
      have hprod := mul_nonneg (sub_nonneg.mpr hS1) hG2pos
      apply quarter_product_bound (chartD A B C) _ k hDp hD4 hk.le
      change k ≤ chartD A B C * (h * chartT A B C *
        (B + chartV A B (chartU0 A B C)) - chartS A B C * B * chartV A B (chartU0 A B C))
      rw [hm20]
      nlinarith only [hprod, hG2]
  have hm3W : 25 * delta ≤ chartMargin3 A B C W := by
    by_cases hbranch : 1 ≤ chartU0 A B C
    · change 25 * delta ≤ chartMargin3 A B C (min 1 (chartU0 A B C))
      rw [min_eq_left hbranch]
      dsimp [chartMargin3]
      rw [hm31]
      linarith only [hG4, hdk, hk]
    · change 25 * delta ≤ chartMargin3 A B C (min 1 (chartU0 A B C))
      rw [min_eq_right (le_of_lt (lt_of_not_ge hbranch))]
      have hh := quarter_product_bound (chartD A B C) (chartMargin3 A B C (chartU0 A B C))
        (100 * delta) hDp hD4 (by positivity) (by dsimp [chartMargin3]; rw [hm30]; linarith only [hdG])
      linarith only [hh]
  have hm2U : k / 8 ≤ chartMargin2 A B C U := by
    have hSB4 : chartS A B C * B ≤ 4 := by
      have hh := mul_nonneg hS (sub_nonneg.mpr hB1)
      nlinarith only [hh, hS4]
    have h1 := mul_nonneg (mul_nonneg h_pos.le hT) (sub_nonneg.mpr hUW)
    have h2 := mul_nonneg (sub_nonneg.mpr hSB4) (sub_nonneg.mpr hUW)
    have hid : chartMargin2 A B C U = chartMargin2 A B C W +
        (h * chartT A B C - chartS A B C * B) * (W - U) := by
      dsimp [chartMargin2, chartV]; ring
    nlinarith only [hid, h1, h2, hWU, hm2W, hdk, hk]
  have hm3U : 24 * delta ≤ chartMargin3 A B C U := by
    have hBC : 0 ≤ B * C := mul_nonneg hB hC
    have hprod := mul_nonneg hBC (sub_nonneg.mpr hUW)
    have hid : chartMargin3 A B C U = chartMargin3 A B C W - (1 - B * C) * (W - U) := by
      dsimp [chartMargin3, chartE]; ring
    nlinarith only [hid, hprod, hWU, hm3W]
  exact ⟨U, hUAB, hU1, hfirst, hm2U, hm3U⟩

theorem quantitative_chart_reciprocal_bounds (A B C k delta : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 < B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1)
    (hk : 0 < k) (hd : 0 ≤ delta) (hdk : delta ≤ k / 200)
    (hdG : delta ≤ chartG3 A B C / 100)
    (hF : k ≤ chartF A B C) (hG1 : k ≤ chartG1 A B C)
    (hG2 : k ≤ chartG2 A B C) (hG4 : k ≤ chartG4 A B C) :
    ∃ U : ℝ, A * B ≤ U ∧ U ≤ 1 ∧
      chartZ1 A B C U ≤ 3 * h - delta / 100 ∧
      chartZ2 A B C U ≤ 3 * h - delta / 100 ∧
      chartZc A B C U ≤ 3 * h - delta / 100 := by
  obtain ⟨U, hABU, hU1, hm1, hm2, hm3⟩ := quantitative_chart_cleared_margins
    A B C k delta hA hA1 hB.le hB1 hC hC1 hk hd hdk hdG hF hG1 hG2 hG4
  obtain ⟨hS1, hT1, _, _, _, _⟩ := compact_chart_basic A B C hA hA1 hB.le hB1 hC hC1
  obtain ⟨hS4, hT6, _, _, _⟩ := compact_chart_uniform_bounds A B C hA hA1 hB.le hB1 hC hC1
  have hTp : 0 < chartT A B C := by linarith only [hT1]
  have hAB : 0 ≤ A * B := mul_nonneg hA hB.le
  have hAB1 : A * B ≤ 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hA1) hB.le
    nlinarith only [hh, hB1]
  have hU : 0 ≤ U := le_trans hAB hABU
  have hCU0 : 0 ≤ C * U := mul_nonneg hC hU
  have hCU1 : C * U ≤ 1 := by
    have h1 := mul_nonneg hC (sub_nonneg.mpr hU1)
    nlinarith only [h1, hC1]
  have hV : 0 ≤ chartV A B U := by dsimp [chartV]; linarith only [hAB, hU1]
  have hV2 : chartV A B U ≤ 2 := by dsimp [chartV]; linarith only [hAB1, hU]
  have hd1 : 0 < chartT A B C * (1 + C * U) := by positivity
  have hd2 : 0 < chartT A B C * (B + chartV A B U) := by positivity
  have hd3 : 0 < 2 * chartT A B C := by positivity
  have hd1b : chartT A B C * (1 + C * U) ≤ 12 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hT6) (show 0 ≤ 1 + C * U by positivity)
    nlinarith only [h1, hCU1]
  have hd2b : chartT A B C * (B + chartV A B U) ≤ 18 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hT6) (show 0 ≤ B + chartV A B U by positivity)
    nlinarith only [h1, hB1, hV2]
  refine ⟨U, hABU, hU1, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hd1).mpr
    have hid : 3 * h * (chartT A B C * (1 + C * U)) - 3 * chartS A B C * U =
        3 * (h * chartT A B C - chartD A B C * U) := by dsimp [chartD]; ring
    have hh := mul_nonneg hd (sub_nonneg.mpr hd1b)
    nlinarith only [hid, hh, hm1, hd]
  · apply (div_le_iff₀ hd2).mpr
    have hid : 3 * h * (chartT A B C * (B + chartV A B U)) -
        3 * chartS A B C * B * chartV A B U = 3 * chartMargin2 A B C U := by
      dsimp [chartMargin2]; ring
    have hh := mul_nonneg hd (sub_nonneg.mpr hd2b)
    nlinarith only [hid, hh, hm2, hdk, hk]
  · apply (div_le_iff₀ hd3).mpr
    have hid : 3 * h * (2 * chartT A B C) - 3 * chartE A B C U =
        3 * chartMargin3 A B C U := by dsimp [chartMargin3]; ring
    have hh := mul_nonneg hd (show 0 ≤ 12 - 2 * chartT A B C by linarith only [hT6])
    nlinarith only [hid, hh, hm3, hd]

theorem reciprocal_slack_lower (Y P mu : ℝ) (_hY : 0 < Y) (hP : 0 < P)
    (hmu : 0 ≤ mu) (hz : Y / P ≤ 3 * h - mu) :
    (cStar + mu / 4) * Y ≤ P := by
  have hc : 0 < cStar := by unfold cStar; positivity
  have hcompare : 3 * h / 4 ≤ cStar := by
    unfold cStar
    have hh := h_bounds
    have hs := Real.sqrt_nonneg (5 : ℝ)
    linarith
  have hprod : (cStar + mu / 4) * (3 * h - mu) ≤ 1 := by
    have hh := mul_nonneg hmu (sub_nonneg.mpr hcompare)
    nlinarith only [hh, sq_nonneg mu, constants_reciprocal]
  have hcross := (div_le_iff₀ hP).mp hz
  have h1 := mul_le_mul_of_nonneg_left hcross (show 0 ≤ cStar + mu / 4 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hprod hP.le
  nlinarith only [h1, h2]

def chartSpectrum (A B C : ℝ) : Fin 4 → ℝ :=
  ![(A * B * C)⁻¹, (B * C)⁻¹, C⁻¹, 1]

/-- A lower bound for the original matrix supremum ratio, obtained from the
three quantitatively improved reciprocal objectives and an actual real
orthogonal realization. Certificate hypotheses are discharged separately. -/
theorem quantitative_chart_original_lower (A B C k delta : ℝ)
    (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B) (hB1 : B ≤ 1)
    (hC : 0 < C) (hC1 : C ≤ 1)
    (hk : 0 < k) (hd : 0 ≤ delta) (hdk : delta ≤ k / 200)
    (hdG : delta ≤ chartG3 A B C / 100)
    (hF : k ≤ chartF A B C) (hG1 : k ≤ chartG1 A B C)
    (hG2 : k ≤ chartG2 A B C) (hG4 : k ≤ chartG4 A B C) :
    cStar + delta / 400 ≤ normalizedWorst (chartSpectrum A B C) := by
  obtain ⟨U, hABU, hU1, hZ1, hZ2, hZc⟩ := quantitative_chart_reciprocal_bounds
    A B C k delta hA.le hA1 hB hB1 hC.le hC1 hk hd hdk hdG hF hG1 hG2 hG4
  obtain ⟨hS1, hT1, ha0, hab, hbc, hcd⟩ := compact_chart_basic A B C
    hA.le hA1 hB.le hB1 hC.le hC1
  have hABC : 0 < A * B * C := by positivity
  have hU : 0 < U := lt_of_lt_of_le (mul_pos hA hB) hABU
  have hV : 0 < chartV A B U := by
    have hh := mul_pos hA hB
    dsimp [chartV]
    linarith only [hh, hU1]
  have hTp : 0 < chartT A B C := by linarith only [hT1]
  have hSp : 0 < chartS A B C := by linarith only [hS1]
  have hCU : 0 < 1 + C * U := by positivity
  have hBV : 0 < B + chartV A B U := by positivity
  have hBC1 : B * C ≤ 1 := le_trans hbc hcd
  have hE : 0 < chartE A B C U := by
    have hp := mul_nonneg (sub_nonneg.mpr hBC1) (sub_nonneg.mpr hU1)
    have hh : 0 < B * (A + 1) * (C + 1) := by positivity
    dsimp [chartE]
    nlinarith only [hp, hh]
  let Y := 3 * chartS A B C / (C * chartT A B C)
  have hY : 0 < Y := by dsimp [Y]; positivity
  let R := (cStar + delta / 400) * Y
  obtain ⟨hi1, hi2, hic⟩ := compact_chart_reciprocal_interfaces A B C U
    (ne_of_gt hC) (ne_of_gt hB) (ne_of_gt hU) (ne_of_gt hV)
    (ne_of_gt hTp) (ne_of_gt hSp) (ne_of_gt hCU) (ne_of_gt hBV) (ne_of_gt hE)
  have hp1 : 0 < 1 + 1 / (C * U) := by positivity
  have hp2 : 0 < 1 / (B * C) + 1 / (C * chartV A B U) := by positivity
  have hpc : 0 < 2 * chartS A B C / (C * chartE A B C U) := by positivity
  have hr1 : R ≤ 1 + 1 / (C * U) := by
    have hh := reciprocal_slack_lower Y _ (delta / 100) hY hp1 (by positivity)
      (by change (3 * chartS A B C / (C * chartT A B C)) / _ ≤ _; rw [hi1]; exact hZ1)
    convert hh using 1 <;> dsimp [R] <;> ring
  have hr2 : R ≤ 1 / (B * C) + 1 / (C * chartV A B U) := by
    have hh := reciprocal_slack_lower Y _ (delta / 100) hY hp2 (by positivity)
      (by change (3 * chartS A B C / (C * chartT A B C)) / _ ≤ _; rw [hi2]; exact hZ2)
    convert hh using 1 <;> dsimp [R] <;> ring
  have hrc : R ≤ 2 * chartS A B C / (C * chartE A B C U) := by
    have hh := reciprocal_slack_lower Y _ (delta / 100) hY hpc (by positivity)
      (by change (3 * chartS A B C / (C * chartT A B C)) / _ ≤ _; rw [hic]; exact hZc)
    convert hh using 1 <;> dsimp [R] <;> ring
  have has : A * B * C ≤ C * U := by nlinarith only [mul_nonneg hC.le (sub_nonneg.mpr hABU)]
  have hsc : C * U ≤ C := by nlinarith only [mul_nonneg hC.le (sub_nonneg.mpr hU1)]
  have hvIdentity : A * B * C + C - C * U = C * chartV A B U := by dsimp [chartV]; ring
  have hEIdentity : protectingDenominator (A * B * C) (B * C) C 1 (C * U) =
      C * chartE A B C U := by dsimp [protectingDenominator, chartE]; ring
  obtain ⟨hSIdentity, hPIdentity⟩ := compact_chart_spectral_identities A B C
  have hbound := protecting_parameter_normalized_lower (A * B * C) (B * C) C 1 (C * U) R
    hABC hab hbc hcd has hsc (by simpa only [div_one] using hr1)
    (by rw [hvIdentity]; exact hr2) (by rw [hSIdentity, hEIdentity]; exact hrc)
  rw [hSIdentity, hPIdentity] at hbound
  have hdiv : R / (3 * chartS A B C / (C * chartT A B C)) = cStar + delta / 400 := by
    change ((cStar + delta / 400) * Y) / Y = _
    field_simp [ne_of_gt hY]
  rw [hdiv] at hbound
  simpa only [chartSpectrum, inv_one] using hbound

theorem compact_chart_certificate_lower (A B C : ℝ)
    (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B) (hB1 : B ≤ 1)
    (hC : 0 < C) (hC1 : C ≤ 1) :
    uniformK ≤ chartF A B C ∧ uniformK ≤ chartG1 A B C ∧
    uniformK ≤ chartG2 A B C ∧ uniformK ≤ chartG4 A B C := by
  have ht : 0 ≤ A * B * C := by positivity
  have hp : 0 ≤ (1 - A) * B * C := by positivity
  have hq : 0 ≤ (1 - B) * C := by positivity
  have hr : 0 ≤ 1 - C := sub_nonneg.mpr hC1
  have hs1 : (1 - A) * B * C + (1 - B) * C + A * B * C = C := by ring
  have hs2 : (1 - A) * B * C + (1 - B) * C + (1 - C) + A * B * C = 1 := by ring
  have hs3 : (1 - A) * B * C + A * B * C = B * C := by ring
  have hF := feasibility_uniform_lower _ _ _ _ ht hp hq hr
  have h1 := g1_uniform_lower _ _ _ _ ht hp hq hr
  have h2 := g2_uniform_lower _ _ _ _ ht hp hq hr
  have h4 := g4_uniform_lower _ _ _ _ ht hp hq hr
  obtain ⟨hiF, hi1, hi2, hi4⟩ := compact_chart_extended_identities A B C
  rw [hs1, hs2, hiF] at hF
  rw [hs1, hs2, hs3, hi1] at h1
  rw [hs1, hs2, hi2] at h2
  rw [hs1, hs2, hi4] at h4
  have hBC2 : 0 < B * C ^ 2 := by positivity
  have hC2 : 0 < C ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hC).mp
    nlinarith only [hF]
  · apply (mul_le_mul_iff_right₀ hBC2).mp
    nlinarith only [h1]
  · apply (mul_le_mul_iff_right₀ hC2).mp
    nlinarith only [h2]
  · apply (mul_le_mul_iff_right₀ hC).mp
    nlinarith only [h4]

def chartEscapeShift (A B C : ℝ) : ℝ := min (uniformK / 200) (chartG3 A B C / 100)

theorem chart_escape_shift_nonnegative (A B C : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) : 0 ≤ chartEscapeShift A B C := by
  have hk := uniformK_pos
  have hg := compact_chart_g3_nonnegative A B C hA hA1 hB hB1 hC hC1
  unfold chartEscapeShift
  positivity

/-- Unconditional quantitative escape for the original matrix ratio. -/
theorem chart_original_escape (A B C : ℝ)
    (hA : 0 < A) (hA1 : A ≤ 1) (hB : 0 < B) (hB1 : B ≤ 1)
    (hC : 0 < C) (hC1 : C ≤ 1) :
    cStar + chartEscapeShift A B C / 400 ≤ normalizedWorst (chartSpectrum A B C) := by
  obtain ⟨hF, h1, h2, h4⟩ := compact_chart_certificate_lower A B C hA hA1 hB hB1 hC hC1
  exact quantitative_chart_original_lower A B C uniformK (chartEscapeShift A B C)
    hA hA1 hB hB1 hC hC1 uniformK_pos
    (chart_escape_shift_nonnegative A B C hA.le hA1 hB.le hB1 hC.le hC1)
    (min_le_left _ _) (min_le_right _ _) hF h1 h2 h4

theorem compact_chart_g3_localization (A B C eps : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (he : 0 < eps) (hehalf : eps ≤ 1 / 2)
    (hg : chartG3 A B C < min (h ^ 2 * eps ^ 3) (eps ^ 4 / 128)) :
    B < eps ∧ 1 - C < eps := by
  have hcgap := compact_chart_c_gap_bound A B C hA hA1 hB hB1 hC hC1
  have hbgap := compact_chart_b_gap_bound A B C hA hA1 hB hB1 hC hC1
  have hgc : chartG3 A B C < h ^ 2 * eps ^ 3 := lt_of_lt_of_le hg (min_le_left _ _)
  have hgb : chartG3 A B C < eps ^ 4 / 128 := lt_of_lt_of_le hg (min_le_right _ _)
  have hCeps : 1 - C < eps := by
    by_contra hn
    have hle : eps ≤ 1 - C := le_of_not_gt hn
    have hm := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (1 - C) ^ 2 + (1 - C) * eps + eps ^ 2 by positivity)
    have hpow : eps ^ 3 ≤ (1 - C) ^ 3 := by nlinarith only [hm]
    have hh := mul_le_mul_of_nonneg_left hpow (sq_nonneg h)
    linarith only [hcgap, hgc, hh]
  refine ⟨?_, hCeps⟩
  by_contra hn
  have hBeps : eps ≤ B := le_of_not_gt hn
  have hBm := mul_nonneg (sub_nonneg.mpr hBeps)
    (show 0 ≤ (B + eps) * (B ^ 2 + eps ^ 2) by positivity)
  have hBpow : eps ^ 4 ≤ B ^ 4 := by nlinarith only [hBm]
  have hCm := mul_nonneg (show 0 ≤ C - 1 / 2 by linarith only [hCeps, hehalf])
    (show 0 ≤ C ^ 2 + C / 2 + 1 / 4 by positivity)
  have hCpow : 1 / 8 ≤ C ^ 3 := by nlinarith only [hCm]
  have h1 := mul_nonneg (sub_nonneg.mpr hBpow) (pow_nonneg hC 3)
  have h2 := mul_nonneg (sub_nonneg.mpr hCpow) (pow_nonneg he.le 4)
  nlinarith only [h1, h2, hbgap, hgb]

def spectralChartA (lam : Fin 4 → ℝ) : ℝ := lam 1 / lam 0
def spectralChartB (lam : Fin 4 → ℝ) : ℝ := lam 2 / lam 1
def spectralChartC (lam : Fin 4 → ℝ) : ℝ := lam 3 / lam 2

theorem spectral_chart_positive (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam) :
    0 < spectralChartA lam ∧ spectralChartA lam ≤ 1 ∧
    0 < spectralChartB lam ∧ spectralChartB lam ≤ 1 ∧
    0 < spectralChartC lam ∧ spectralChartC lam ≤ 1 := by
  obtain ⟨hp, h10, h21, h32⟩ := hlam
  dsimp [spectralChartA, spectralChartB, spectralChartC]
  refine ⟨div_pos (hp 1) (hp 0), ?_, div_pos (hp 2) (hp 1), ?_, div_pos (hp 3) (hp 2), ?_⟩
  · apply (div_le_iff₀ (hp 0)).mpr
    simpa only [one_mul] using h10
  · apply (div_le_iff₀ (hp 1)).mpr
    simpa only [one_mul] using h21
  · apply (div_le_iff₀ (hp 2)).mpr
    simpa only [one_mul] using h32

theorem spectral_chart_scaled_spectrum (lam : Fin 4 → ℝ) (hp : ∀ i, 0 < lam i) :
    chartSpectrum (spectralChartA lam) (spectralChartB lam) (spectralChartC lam) =
      (fun i => (lam 3)⁻¹ * lam i) := by
  have h0 := ne_of_gt (hp 0)
  have h1 := ne_of_gt (hp 1)
  have h2 := ne_of_gt (hp 2)
  have h3 := ne_of_gt (hp 3)
  ext i
  fin_cases i <;>
    norm_num [chartSpectrum, spectralChartA, spectralChartB, spectralChartC,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> field_simp <;> rfl

/-- Quantitative necessity estimate for every original positive ordered
spectrum, not just normalized inverse spectra. -/
theorem original_spectral_escape (lam : Fin 4 → ℝ) (hlam : positiveOrderedSpectrum lam) :
    cStar + chartEscapeShift (spectralChartA lam) (spectralChartB lam) (spectralChartC lam) / 400 ≤
      normalizedWorst lam := by
  obtain ⟨hA, hA1, hB, hB1, hC, hC1⟩ := spectral_chart_positive lam hlam
  have hh := chart_original_escape (spectralChartA lam) (spectralChartB lam) (spectralChartC lam)
    hA hA1 hB hB1 hC hC1
  rw [spectral_chart_scaled_spectrum lam hlam.1,
    normalizedWorst_mul lam hlam.1 ((lam 3)⁻¹) (inv_pos.mpr (hlam.1 3))] at hh
  exact hh

theorem sharp_sequence_escape_shift_tends_zero (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (hrho : Filter.Tendsto (fun n => normalizedWorst (lam n)) Filter.atTop (nhds cStar)) :
    Filter.Tendsto (fun n => chartEscapeShift (spectralChartA (lam n))
      (spectralChartB (lam n)) (spectralChartC (lam n))) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun n => 400 * (normalizedWorst (lam n) - cStar))
      Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => cStar) Filter.atTop (nhds cStar) := tendsto_const_nhds
    simpa using (hrho.sub hconst).const_mul 400
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    obtain ⟨hA, hA1, hB, hB1, hC, hC1⟩ := spectral_chart_positive (lam n) (hlam n)
    exact chart_escape_shift_nonnegative _ _ _ hA.le hA1 hB.le hB1 hC.le hC1
  · intro n
    have hh := original_spectral_escape (lam n) (hlam n)
    linarith only [hh]

theorem chart_escape_localization (A B C eps : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (he : 0 < eps) (hehalf : eps ≤ 1 / 2)
    (hs : chartEscapeShift A B C <
      min (uniformK / 200) (min (h ^ 2 * eps ^ 3) (eps ^ 4 / 128) / 100)) :
    B < eps ∧ 1 - C < eps := by
  apply compact_chart_g3_localization A B C eps hA hA1 hB hB1 hC hC1 he hehalf
  unfold chartEscapeShift at hs
  by_cases hbranch : uniformK / 200 ≤ chartG3 A B C / 100
  · rw [min_eq_left hbranch] at hs
    exact False.elim (not_lt_of_ge (min_le_left _ _) hs)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hbranch))] at hs
    have hh := lt_of_lt_of_le hs (min_le_right _ _)
    linarith only [hh]

/-- Necessity direction of frozen C08 for the original matrix ratio. -/
theorem spectral_sharpness_necessity (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n))
    (hrho : Filter.Tendsto (fun n => normalizedWorst (lam n)) Filter.atTop (nhds cStar)) :
    Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1) := by
  have hs := sharp_sequence_escape_shift_tends_zero lam hlam hrho
  have hlocal (eps : ℝ) (he : 0 < eps) :
      ∃ N : ℕ, ∀ n ≥ N, spectralChartB (lam n) < eps ∧
        1 - spectralChartC (lam n) < eps := by
    let e := min eps (1 / 2)
    have hep : 0 < e := by dsimp [e]; positivity
    let eta := min (uniformK / 200) (min (h ^ 2 * e ^ 3) (e ^ 4 / 128) / 100)
    have heta : 0 < eta := by
      have hk := uniformK_pos
      have hh := h_pos
      dsimp [eta]
      positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs eta heta
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨hA, hA1, hB, hB1, hC, hC1⟩ := spectral_chart_positive (lam n) (hlam n)
    have hsmall := hN n hn
    have hnonneg := chart_escape_shift_nonnegative _ _ _ hA.le hA1 hB.le hB1 hC.le hC1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hsmall
    have hh := chart_escape_localization _ _ _ e hA.le hA1 hB.le hB1 hC.le hC1 hep
      (min_le_right _ _) hsmall
    exact ⟨lt_of_lt_of_le hh.1 (min_le_left _ _), lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro eps he
    obtain ⟨N, hN⟩ := hlocal eps he
    refine ⟨N, ?_⟩
    intro n hn
    have hB := (spectral_chart_positive (lam n) (hlam n)).2.2.1
    dsimp [spectralChartB] at hB
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hB.le]
    simpa only [spectralChartB] using (hN n hn).1
  · apply Metric.tendsto_atTop.mpr
    intro eps he
    obtain ⟨N, hN⟩ := hlocal eps he
    refine ⟨N, ?_⟩
    intro n hn
    have hC1 := (spectral_chart_positive (lam n) (hlam n)).2.2.2.2.2
    dsimp [spectralChartC] at hC1
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hC1)]
    have hh := (hN n hn).2
    dsimp [spectralChartC] at hh
    linarith only [hh]

theorem spectral_sharpness_iff (lam : ℕ → Fin 4 → ℝ)
    (hlam : ∀ n, positiveOrderedSpectrum (lam n)) :
    Filter.Tendsto (fun n => normalizedWorst (lam n)) Filter.atTop (nhds cStar) ↔
    (Filter.Tendsto (fun n => lam n 2 / lam n 1) Filter.atTop (nhds 0) ∧
     Filter.Tendsto (fun n => lam n 3 / lam n 2) Filter.atTop (nhds 1)) := by
  constructor
  · exact spectral_sharpness_necessity lam hlam
  · rintro ⟨hgap, htail⟩
    exact spectral_sharpness_sufficiency lam hlam hgap htail

#print axioms spectral_sharpness_iff
#print axioms spectral_sharpness_necessity
#print axioms original_spectral_escape
#print axioms chart_original_escape
#print axioms compact_chart_g3_localization
#print axioms quantitative_chart_original_lower
#print axioms quantitative_chart_reciprocal_bounds
#print axioms reciprocal_slack_lower
#print axioms quantitative_chart_cleared_margins
#print axioms compact_chart_b_gap_bound
#print axioms compact_chart_c_gap_bound

#print axioms compact_chart_denominator_positive
#print axioms compact_chart_g3_zero_iff
#print axioms compact_chart_g3_positive_iff

end
end PriceOfChoosingTwo
