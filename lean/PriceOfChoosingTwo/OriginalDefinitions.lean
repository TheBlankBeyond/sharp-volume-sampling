import PriceOfChoosingTwo.Core
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Original matrix objects and the target proposition.
Definitions alone are not proofs. MatrixBridge separately proves
`sharpMatrixComparison` and the sharpness declarations for these objects. -/
namespace PriceOfChoosingTwo

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

def pairEmbedding : Fin 6 → Fin 2 → Fin 4
  | 0 => ![0,1]
  | 1 => ![0,2]
  | 2 => ![0,3]
  | 3 => ![1,2]
  | 4 => ![1,3]
  | _ => ![2,3]

noncomputable def residual (K : Mat4) (i : Fin 6) : ℝ :=
  Matrix.trace (K - (K.submatrix id (pairEmbedding i)) *
    (K.submatrix (pairEmbedding i) (pairEmbedding i))⁻¹ *
    (K.submatrix (pairEmbedding i) id))

noncomputable def bestPair (K : Mat4) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (residual K)

def realOrthogonal (V : Mat4) : Prop := V.transpose * V = 1

def orbitKernel (lam : Fin 4 → ℝ) (V : Mat4) : Mat4 :=
  V.transpose * Matrix.diagonal lam * V

def positiveOrderedSpectrum (lam : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 < lam i) ∧ lam 1 ≤ lam 0 ∧ lam 2 ≤ lam 1 ∧ lam 3 ≤ lam 2

def spectrumE2 (lam : Fin 4 → ℝ) : ℝ :=
  lam 0*lam 1 + lam 0*lam 2 + lam 0*lam 3 + lam 1*lam 2 + lam 1*lam 3 + lam 2*lam 3

def spectrumE3 (lam : Fin 4 → ℝ) : ℝ :=
  lam 0*lam 1*lam 2 + lam 0*lam 1*lam 3 + lam 0*lam 2*lam 3 + lam 1*lam 2*lam 3

noncomputable def volumeProbability (K : Mat4) (lam : Fin 4 → ℝ) (i : Fin 6) : ℝ :=
  (K.submatrix (pairEmbedding i) (pairEmbedding i)).det / spectrumE2 lam

noncomputable def volumeMean (K : Mat4) (lam : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 6, volumeProbability K lam i * residual K i

noncomputable def classicalY (lam : Fin 4 → ℝ) : ℝ :=
  3 * spectrumE3 lam / spectrumE2 lam

noncomputable def worstOrientationBest (lam : Fin 4 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ V : Mat4, realOrthogonal V ∧ v = bestPair (orbitKernel lam V)}

def SharpMatrixComparison : Prop :=
  ∀ lam : Fin 4 → ℝ, positiveOrderedSpectrum lam →
    cStar * classicalY lam < worstOrientationBest lam

end PriceOfChoosingTwo
