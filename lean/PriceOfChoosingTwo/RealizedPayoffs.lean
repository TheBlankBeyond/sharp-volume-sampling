import PriceOfChoosingTwo.Homogeneity

/-! Arbitrary protecting-parameter realization and original-object lower bounds.
The original selected-pair residual uses the complementary inverse-block index. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000

noncomputable def protectingPayoffVector (a b c d s : ℝ) : Fin 6 → ℝ :=
  ![2*(a+b+c+d)/protectingDenominator a b c d s, 1/d+1/s,
    2*(a+b+c+d)/protectingDenominator a b c d s,
    2*(a+b+c+d)/protectingDenominator a b c d s, 1/b+1/(a+c-s),
    2*(a+b+c+d)/protectingDenominator a b c d s]

theorem structured_reciprocal_residuals (a b c d s : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (has : a ≤ s) (hsc : s ≤ c) :
    ∃ V : Mat4, realOrthogonal V ∧ ∀ i : Fin 6,
      residual (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) i =
        protectingPayoffVector a b c d s i.rev := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  obtain ⟨V,k,hV,hL,hk⟩ := structured_inverse_realization a b c d s (le_trans hab hbc) has hsc
  have hK := orthogonal_orbit_posDef _ hpos V hV
  have hinv := orthogonal_orbit_inverse _ (fun i => ne_of_gt (hpos i)) V hV
  have hv : (fun i => ((![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i)⁻¹) = ![a,b,c,d] := by
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three]
  rw [hv] at hinv
  refine ⟨V,hV,?_⟩
  intro i
  rw [residual_inverse_complement _ hK i, hinv, hL,
    structured_inverse_pair_payoffs a b c d s k ha hab hbc hcd has hsc hk i.rev]
  rfl

theorem protecting_parameter_worst_lower (a b c d s R : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (has : a ≤ s) (hsc : s ≤ c)
    (h1 : R ≤ 1/d+1/s) (h2 : R ≤ 1/b+1/(a+c-s))
    (h3 : R ≤ 2*sum4 a b c d/protectingDenominator a b c d s) :
    R ≤ worstOrientationBest ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  obtain ⟨V,hV,hres⟩ := structured_reciprocal_residuals a b c d s ha hab hbc hcd has hsc
  have hvector : ∀ j : Fin 6, R ≤ protectingPayoffVector a b c d s j := by
    intro j
    fin_cases j <;> norm_num [protectingPayoffVector] <;>
      first
      | simpa [one_div] using h1
      | simpa [one_div] using h2
      | simpa [sum4] using h3
  have hmin : R ≤ bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) := by
    unfold bestPair
    apply (Finset.le_inf'_iff Finset.univ_nonempty _).mpr
    intro i hi
    rw [hres i]
    exact hvector i.rev
  have hsup : bestPair (orbitKernel ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] V) ≤
      worstOrientationBest ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] :=
    le_csSup (orbit_best_bddAbove _ hpos) ⟨V,hV,rfl⟩
  exact le_trans hmin hsup

theorem protecting_parameter_normalized_lower (a b c d s R : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (has : a ≤ s) (hsc : s ≤ c)
    (h1 : R ≤ 1/d+1/s) (h2 : R ≤ 1/b+1/(a+c-s))
    (h3 : R ≤ 2*sum4 a b c d/protectingDenominator a b c d s) :
    R/(3*sum4 a b c d/e2four a b c d) ≤ normalizedWorst ![a⁻¹,b⁻¹,c⁻¹,d⁻¹] := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hpos : ∀ i : Fin 4, 0 < (![a⁻¹,b⁻¹,c⁻¹,d⁻¹] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three] <;> positivity
  have hY := classicalY_pos _ hpos
  have hbound := protecting_parameter_worst_lower a b c d s R ha hab hbc hcd has hsc h1 h2 h3
  have hratio := div_le_div_of_nonneg_right hbound hY.le
  unfold normalizedWorst
  rwa [reciprocal_classicalY a b c d ha hb hc hd] at hratio ⊢

#print axioms structured_reciprocal_residuals
#print axioms protecting_parameter_worst_lower
#print axioms protecting_parameter_normalized_lower

end PriceOfChoosingTwo
