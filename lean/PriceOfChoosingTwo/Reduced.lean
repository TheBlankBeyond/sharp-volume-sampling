import PriceOfChoosingTwo.Certificates

namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000

def sum4 (a b c d : ℝ) := a+b+c+d
def e2four (a b c d : ℝ) := a*b+a*c+a*d+b*c+b*d+c*d

theorem ordered_margins (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let S := sum4 a b c d
    let P := e2four a b c d
    0 < d*S-h*P ∧ 0 < h*P*(a+d)-a*d*S ∧
    0 < h*P*(a+b)-a*b*S ∧
    0 < h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h^2*P^2 ∧
    0 < ((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d ∧
    0 < 2*h*P-(a+b)*(c+d) := by
  have hp := sub_nonneg.mpr hab
  have hq := sub_nonneg.mpr hbc
  have hr := sub_nonneg.mpr hcd
  have h0 := g0_positive a (b-a) (c-b) (d-c) ha hp hq hr
  have hf := feasibility_positive a (b-a) (c-b) (d-c) ha hp hq hr
  have h1 := g1_positive a (b-a) (c-b) (d-c) ha hp hq hr
  have h2 := g2_positive a (b-a) (c-b) (d-c) ha hp hq hr
  have h3 := g3_positive a (b-a) (c-b) (d-c) ha hp hq hr
  have h4 := g4_positive a (b-a) (c-b) (d-c) ha hp hq hr
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h0 using 1; dsimp [g0, sum4, e2four]; ring
  · convert hf using 1; dsimp [feasibility, sum4, e2four]; ring
  · convert h1 using 1; dsimp [g1, sum4, e2four]; ring
  · convert h2 using 1; dsimp [g2, sum4, e2four]; ring
  · convert h3 using 1; dsimp [g3, sum4, e2four]; ring
  · convert h4 using 1; dsimp [g4, sum4, e2four]; ring

/- The scalar protecting problem is written without divisions first. This is
   the reduced inequality, not an assumption of the original matrix theorem. -/
theorem protecting_parameter (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let S := sum4 a b c d
    let P := e2four a b c d
    let θ := h*P/S
    ∃ s : ℝ, a ≤ s ∧ s ≤ c ∧
      d*s ≤ θ*(d+s) ∧
      b*(a+c-s) < θ*(b+a+c-s) ∧
      a*c+a*d+b*d+c*d+(b-d)*s < 2*h*P := by
  dsimp
  let S := sum4 a b c d
  let P := e2four a b c d
  let D := d*S-h*P
  let θ := h*P/S
  let s0 := h*P*d/D
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hS : 0 < S := by dsimp [S, sum4]; positivity
  have hP : 0 < P := by dsimp [P, e2four]; positivity
  have margins := ordered_margins a b c d ha hab hbc hcd
  change 0 < D ∧ _ at margins
  obtain ⟨hD, hF, hG1, hG2, hG3, hG4⟩ := margins
  have hsa : a < s0 := by
    apply (lt_div_iff₀ hD).2
    dsimp [D, S, P] at *
    nlinarith only [hF]
  have hs0eq : D*s0 = h*P*d := by dsimp [s0]; field_simp
  have hDtheta : S*(d-θ) = D := by dsimp [θ, D]; field_simp
  have hthetad : θ < d := by nlinarith [hDtheta]
  have hθ : 0 < θ := div_pos (mul_pos h_pos hP) hS
  refine ⟨min c s0, le_min (le_trans hab hbc) (le_of_lt hsa), min_le_left _ _, ?_, ?_, ?_⟩
  · have hsm := min_le_right c s0
    have heq : θ*(d+s0)-d*s0 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (ne_of_gt hS)
      calc S*(θ*(d+s0)-d*s0) = h*P*d-D*s0 := by
             dsimp [θ, D]; field_simp; ring
           _ = 0 := by rw [hs0eq]; ring
    nlinarith only [hsm, hthetad, heq]
  · by_cases hbranch : c ≤ s0
    · rw [min_eq_left hbranch]
      have hid : S*(θ*(b+a+c-c)-b*(a+c-c)) = h*P*(a+b)-a*b*S := by
        dsimp [θ]; field_simp; ring
      nlinarith only [hS, hG1, hid]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hbranch))]
      have hid : D*(θ*(b+a+c-s0)-b*(a+c-s0)) =
        h*P*(d*(a+2*b+c)+b*(a+c))-b*d*(a+c)*S-h^2*P^2 := by
        dsimp only [θ, s0]
        field_simp [ne_of_gt hS, ne_of_gt hD]
        dsimp [D, S, sum4]
        ring
      nlinarith only [hD, hG2, hid]
  · by_cases hbranch : c ≤ s0
    · rw [min_eq_left hbranch]
      nlinarith only [hG4]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hbranch))]
      have hid : D*(2*h*P-(a*c+a*d+b*d+c*d+(b-d)*s0)) =
        ((2*h-1)*P+b*(a+c))*(d*S-h*P)+(d-b)*h*P*d := by
        dsimp only [s0]
        field_simp [ne_of_gt hD]
        dsimp [D, P, S, e2four, sum4]
        ring
      nlinarith only [hD, hG3, hid]

#print axioms ordered_margins
#print axioms protecting_parameter

theorem strict_protecting_parameter (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let S := sum4 a b c d
    let P := e2four a b c d
    let θ := h*P/S
    ∃ s : ℝ, a ≤ s ∧ s ≤ c ∧
      d*s < θ*(d+s) ∧ b*(a+c-s) < θ*(b+a+c-s) ∧
      a*c+a*d+b*d+c*d+(b-d)*s < 2*h*P := by
  let S := sum4 a b c d
  let P := e2four a b c d
  let θ := h*P/S
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hS : 0 < S := by dsimp [S, sum4]; positivity
  have hP : 0 < P := by dsimp [P, e2four]; positivity
  have hθ : 0 < θ := div_pos (mul_pos h_pos hP) hS
  obtain ⟨s, has, hsc, h1, h2, h3⟩ := protecting_parameter a b c d ha hab hbc hcd
  change d*s ≤ θ*(d+s) at h1
  change b*(a+c-s) < θ*(b+a+c-s) at h2
  change a*c+a*d+b*d+c*d+(b-d)*s < 2*h*P at h3
  change ∃ s : ℝ, a ≤ s ∧ s ≤ c ∧ d*s < θ*(d+s) ∧
    b*(a+c-s) < θ*(b+a+c-s) ∧ a*c+a*d+b*d+c*d+(b-d)*s < 2*h*P
  by_cases hstrict : d*s < θ*(d+s)
  · exact ⟨s, has, hsc, hstrict, h2, h3⟩
  · have heq : d*s = θ*(d+s) := le_antisymm h1 (le_of_not_gt hstrict)
    have margins := ordered_margins a b c d ha hab hbc hcd
    have hD : 0 < d*S-h*P := margins.1
    have hF : 0 < h*P*(a+d)-a*d*S := margins.2.1
    have hid : S*(θ*(d+a)-d*a) = h*P*(a+d)-a*d*S := by
      dsimp [θ]; field_simp; ring
    have h1a : d*a < θ*(d+a) := by nlinarith only [hid, hS, hF]
    have hsa : a < s := by nlinarith
    have hthetad : θ < d := by
      have hid : S*(d-θ) = d*S-h*P := by dsimp [θ]; field_simp
      nlinarith only [hid, hD, hS]
    let q2 := θ*(b+a+c-s)-b*(a+c-s)
    let q3 := 2*h*P-(a*c+a*d+b*d+c*d+(b-d)*s)
    let M := d+b+θ+1
    have hq2 : 0 < q2 := sub_pos.mpr h2
    have hq3 : 0 < q3 := sub_pos.mpr h3
    have hM : 0 < M := by dsimp [M]; positivity
    have hsmall : 0 < min (s-a) (min (q2/M) (q3/M)) := by positivity
    obtain ⟨δ, hδ, hδsmall⟩ := exists_between hsmall
    have hδa : δ < s-a := lt_of_lt_of_le hδsmall (min_le_left _ _)
    have hδq : δ < min (q2/M) (q3/M) := lt_of_lt_of_le hδsmall (min_le_right _ _)
    have hδ2 : δ*M < q2 := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hδq (min_le_left _ _))
    have hδ3 : δ*M < q3 := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hδq (min_le_right _ _))
    refine ⟨s-δ, by linarith, by linarith, ?_, ?_, ?_⟩
    · have hprod := mul_pos (sub_pos.mpr hthetad) hδ
      nlinarith
    · have hsafe : 0 ≤ δ*(M-(b-θ)) := by
        apply mul_nonneg hδ.le
        dsimp [M]; linarith
      dsimp [q2] at hδ2
      nlinarith only [hδ2, hsafe]
    · have hsafe : 0 ≤ δ*(M-(d-b)) := by
        apply mul_nonneg hδ.le
        dsimp [M]; linarith
      dsimp [q3] at hδ3
      nlinarith only [hδ3, hsafe]

#print axioms strict_protecting_parameter

/-- Full strict scalar payoff theorem on the complete positive ordered domain.
The separate matrix-realization bridge has not been formalized here. -/
theorem universal_reduced_payoffs (a b c d : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ s : ℝ, a ≤ s ∧ s ≤ c ∧
      cStar * (3 * sum4 a b c d / e2four a b c d) < 1/d+1/s ∧
      cStar * (3 * sum4 a b c d / e2four a b c d) < 1/b+1/(a+c-s) ∧
      cStar * (3 * sum4 a b c d / e2four a b c d) <
        2 * sum4 a b c d / (a*c+a*d+b*d+c*d+(b-d)*s) := by
  let S := sum4 a b c d
  let P := e2four a b c d
  let θ := h*P/S
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hS : 0 < S := by dsimp [S, sum4]; positivity
  have hP : 0 < P := by dsimp [P, e2four]; positivity
  have hθ : 0 < θ := div_pos (mul_pos h_pos hP) hS
  obtain ⟨s, has, hsc, h1, h2, h3⟩ := strict_protecting_parameter a b c d ha hab hbc hcd
  change d*s < θ*(d+s) at h1
  change b*(a+c-s) < θ*(b+a+c-s) at h2
  change a*c+a*d+b*d+c*d+(b-d)*s < 2*h*P at h3
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hv : 0 < a+c-s := by linarith
  let E := a*c+a*d+b*d+c*d+(b-d)*s
  have hEc : 0 < (a+b)*(c+d) := by positivity
  have hmon : 0 ≤ (d-b)*(c-s) := mul_nonneg (by linarith) (by linarith)
  have hE : 0 < E := by dsimp [E]; nlinarith only [hEc,hmon]
  have hconst : cStar * (3*S/P) = 1/θ := by
    dsimp [θ]
    field_simp [ne_of_gt hP, ne_of_gt hS, ne_of_gt h_pos]
    nlinarith [constants_reciprocal]
  change ∃ s : ℝ, a ≤ s ∧ s ≤ c ∧ cStar*(3*S/P) < 1/d+1/s ∧
    cStar*(3*S/P) < 1/b+1/(a+c-s) ∧ cStar*(3*S/P) < 2*S/(a*c+a*d+b*d+c*d+(b-d)*s)
  rw [hconst]
  refine ⟨s,has,hsc,?_,?_,?_⟩
  · have hi : (1/d+1/s-1/θ)*(d*s*θ) = θ*(d+s)-d*s := by
      field_simp; ring
    have hm : 0 < d*s*θ := by positivity
    nlinarith only [hi,hm,h1]
  · have hi : (1/b+1/(a+c-s)-1/θ)*(b*(a+c-s)*θ) = θ*(b+a+c-s)-b*(a+c-s) := by
      field_simp; ring
    have hm : 0 < b*(a+c-s)*θ := by positivity
    nlinarith only [hi,hm,h2]
  · change 1/θ < 2*S/E
    have hi : (2*S/E-1/θ)*(E*θ) = 2*h*P-E := by
      dsimp [θ]
      field_simp [ne_of_gt hS,ne_of_gt hP,ne_of_gt h_pos,ne_of_gt hE]
    have hm : 0 < E*θ := by positivity
    change E < 2*h*P at h3
    nlinarith only [hi,hm,h3]

#print axioms universal_reduced_payoffs

end PriceOfChoosingTwo
