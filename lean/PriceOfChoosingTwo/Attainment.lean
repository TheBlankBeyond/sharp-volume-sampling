import PriceOfChoosingTwo.MatrixBridge
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000

theorem realOrthogonal_entry_bounds (V : Mat4) (hV : realOrthogonal V) (i j : Fin 4) :
    -1 ≤ V i j ∧ V i j ≤ 1 := by
  have hsum : ∑ k : Fin 4, V k j * V k j = 1 := by
    have hh := congrFun (congrFun hV j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hh
  have hterm : V i j * V i j ≤ ∑ k : Fin 4, V k j * V k j :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (V k j)) (Finset.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (V i j-1),sq_nonneg (V i j+1)]

theorem realOrthogonal_isCompact : IsCompact {V : Mat4 | realOrthogonal V} := by
  have hclosed : IsClosed {V : Mat4 | realOrthogonal V} := by
    unfold realOrthogonal
    exact isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set Mat4) := isCompact_Icc.matrix
  apply hbox.of_isClosed_subset hclosed
  intro V hV i j
  exact realOrthogonal_entry_bounds V hV i j

theorem orbit_residual_continuousAt (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i)
    (i : Fin 6) (V : Mat4) (hV : realOrthogonal V) :
    ContinuousAt (fun W : Mat4 => residual (orbitKernel lam W) i) V := by
  have hK : Continuous (fun W : Mat4 => orbitKernel lam W) := by
    unfold orbitKernel; fun_prop
  have hA := hK.matrix_submatrix (pairEmbedding i) (pairEmbedding i)
  have hLeft := hK.matrix_submatrix id (pairEmbedding i)
  have hRight := hK.matrix_submatrix (pairEmbedding i) id
  have hSPD := (orthogonal_orbit_posDef lam hpos V hV).submatrix (pairEmbedding_injective i)
  have hdet : (orbitKernel lam V |>.submatrix (pairEmbedding i) (pairEmbedding i)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hSPD.isUnit).ne_zero
  have hInv : ContinuousAt (fun W : Mat4 =>
      (orbitKernel lam W |>.submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) V := by
    have hInvAt := continuousAt_matrix_inv
      (orbitKernel lam V |>.submatrix (pairEmbedding i) (pairEmbedding i))
      (by simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet))
    exact ContinuousAt.comp
      (f := fun W : Mat4 => (orbitKernel lam W).submatrix (pairEmbedding i) (pairEmbedding i))
      (g := fun M : Matrix (Fin 2) (Fin 2) ℝ => M⁻¹)
      (x := V) hInvAt hA.continuousAt
  have hmul1 : Continuous (fun x : (Matrix (Fin 4) (Fin 2) ℝ) ×
      (Matrix (Fin 2) (Fin 2) ℝ) => x.1*x.2) := continuous_fst.matrix_mul continuous_snd
  have hm1 := hmul1.continuousAt.comp (hLeft.continuousAt.prodMk hInv)
  have hmul2 : Continuous (fun x : (Matrix (Fin 4) (Fin 2) ℝ) ×
      (Matrix (Fin 2) (Fin 4) ℝ) => x.1*x.2) := continuous_fst.matrix_mul continuous_snd
  have hm2 := hmul2.continuousAt.comp (hm1.prodMk hRight.continuousAt)
  have hTr : Continuous (fun M : Mat4 => Matrix.trace M) := continuous_id.matrix_trace
  exact hTr.continuousAt.comp (hK.continuousAt.sub hm2)

theorem orbit_bestPair_continuousOn (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) :
    ContinuousOn (fun V : Mat4 => bestPair (orbitKernel lam V))
      {V : Mat4 | realOrthogonal V} := by
  unfold bestPair
  apply ContinuousOn.finset_inf'_apply Finset.univ_nonempty
  intro i hi V hV
  exact (orbit_residual_continuousAt lam hpos i V hV).continuousWithinAt

/-- The supremum in the formal definitions is an attained maximum, as in the manuscript. -/
theorem worstOrientationBest_attained (lam : Fin 4 → ℝ) (hpos : ∀ i, 0 < lam i) :
    ∃ V : Mat4, realOrthogonal V ∧
      worstOrientationBest lam = bestPair (orbitKernel lam V) := by
  have hne : ({V : Mat4 | realOrthogonal V}).Nonempty := by
    refine ⟨1, ?_⟩
    simp [realOrthogonal]
  obtain ⟨V,hV,hmax⟩ := realOrthogonal_isCompact.exists_isMaxOn hne
    (orbit_bestPair_continuousOn lam hpos)
  refine ⟨V,hV,le_antisymm ?_ ?_⟩
  · apply csSup_le
    · exact ⟨bestPair (orbitKernel lam V),V,hV,rfl⟩
    · rintro x ⟨W,hW,rfl⟩
      exact hmax hW
  · exact le_csSup (orbit_best_bddAbove lam hpos) ⟨V,hV,rfl⟩

#print axioms realOrthogonal_isCompact
#print axioms orbit_residual_continuousAt
#print axioms worstOrientationBest_attained

end PriceOfChoosingTwo
