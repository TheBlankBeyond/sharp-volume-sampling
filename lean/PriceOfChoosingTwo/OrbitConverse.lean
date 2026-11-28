import PriceOfChoosingTwo.OrbitGeometry
import PriceOfChoosingTwo.ProjectorStability

/-! Converse signed-coordinate orbit geometry and exact maximizing-projector
set identification. Authored separately from OrbitGeometry's forward lift. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def twoCoordinateBlock (Q : Mat4) (x y : Fin 4) : Mat2 :=
  !![Q x x,Q x y;Q y x,Q y y]

theorem twoCoordinateBlock_pair (Q : Mat4) (i : Fin 6) :
    twoCoordinateBlock Q (pairEmbedding i 0) (pairEmbedding i 1) =
      Q.submatrix (pairEmbedding i) (pairEmbedding i) := by
  ext j k
  fin_cases j <;> fin_cases k <;> rfl

theorem twoCoordinateBlock_swap_det (Q : Mat4) (x y : Fin 4) :
    (twoCoordinateBlock Q y x).det=(twoCoordinateBlock Q x y).det := by
  norm_num [twoCoordinateBlock,Matrix.det_fin_two]
  ring

theorem twoCoordinateBlock_swap_inverse_trace (Q : Mat4) (x y : Fin 4) :
    Matrix.trace ((twoCoordinateBlock Q y x)⁻¹)=Matrix.trace ((twoCoordinateBlock Q x y)⁻¹) := by
  rw [boundary_any_two_inverse_trace,boundary_any_two_inverse_trace,twoCoordinateBlock_swap_det]
  congr 1
  norm_num [twoCoordinateBlock]
  ring

theorem pair_covers_distinct_coordinates (x y : Fin 4) (hne : x ≠ y) :
    ∃ i : Fin 6, (pairEmbedding i 0=x ∧ pairEmbedding i 1=y) ∨
      (pairEmbedding i 0=y ∧ pairEmbedding i 1=x) := by
  fin_cases x <;> fin_cases y <;> first | exact False.elim (hne rfl) | decide

theorem canonical_two_coordinate_payoff (x y : Fin 4) (hne : x ≠ y)
    (hdet : 0 < (twoCoordinateBlock (boundaryProjector canonicalBoundaryFrame) x y).det) :
    Matrix.trace ((twoCoordinateBlock (boundaryProjector canonicalBoundaryFrame) x y)⁻¹)=gamma := by
  obtain ⟨i,hpair⟩ := pair_covers_distinct_coordinates x y hne
  rcases hpair with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · rw [←hx,←hy,twoCoordinateBlock_pair] at hdet ⊢
    exact canonical_boundary_frame_finite_payoffs i hdet
  · rw [←hx,←hy,twoCoordinateBlock_swap_det,twoCoordinateBlock_pair] at hdet
    rw [←hx,←hy,twoCoordinateBlock_swap_inverse_trace,twoCoordinateBlock_pair]
    exact canonical_boundary_frame_finite_payoffs i hdet

theorem signed_image_block_det (Q : Mat4) (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4))
    (hd : ∀ i, delta i^2=1) (i : Fin 6) :
    ((signedCoordinateImage delta sigma Q).submatrix (pairEmbedding i) (pairEmbedding i)).det =
      (twoCoordinateBlock Q (sigma (pairEmbedding i 0)) (sigma (pairEmbedding i 1))).det := by
  have h0 := hd (pairEmbedding i 0)
  have h1 := hd (pairEmbedding i 1)
  norm_num [Matrix.det_fin_two,Matrix.submatrix,signedCoordinateImage,twoCoordinateBlock]
  ring_nf
  rw [h0,h1]
  ring

theorem signed_image_block_numerator (Q : Mat4) (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4))
    (hd : ∀ i, delta i^2=1) (i : Fin 6) :
    (signedCoordinateImage delta sigma Q) (pairEmbedding i 0) (pairEmbedding i 0) +
      (signedCoordinateImage delta sigma Q) (pairEmbedding i 1) (pairEmbedding i 1) =
    Q (sigma (pairEmbedding i 0)) (sigma (pairEmbedding i 0)) +
      Q (sigma (pairEmbedding i 1)) (sigma (pairEmbedding i 1)) := by
  have h0 := hd (pairEmbedding i 0)
  have h1 := hd (pairEmbedding i 1)
  unfold signedCoordinateImage
  ring_nf
  rw [h0,h1]
  ring

theorem signed_image_block_inverse_trace (Q : Mat4) (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4))
    (hd : ∀ i, delta i^2=1) (i : Fin 6) :
    Matrix.trace (((signedCoordinateImage delta sigma Q).submatrix (pairEmbedding i) (pairEmbedding i))⁻¹) =
      Matrix.trace ((twoCoordinateBlock Q (sigma (pairEmbedding i 0)) (sigma (pairEmbedding i 1)))⁻¹) := by
  rw [boundary_any_two_inverse_trace,boundary_any_two_inverse_trace,signed_image_block_det Q delta sigma hd]
  have hh := signed_image_block_numerator Q delta sigma hd i
  simpa only [Matrix.submatrix,twoCoordinateBlock,Matrix.cons_val_zero,Matrix.cons_val_one] using
    congrArg (fun r : ℝ => r/(twoCoordinateBlock Q (sigma (pairEmbedding i 0)) (sigma (pairEmbedding i 1))).det) hh

theorem signed_orbit_frame_maximizes (U : BoundaryFrame) (hU : U.transpose*U=1)
    (horbit : SignedCoordinateOrbit (boundaryProjector U)) : boundaryGameValue U hU=gamma := by
  obtain ⟨delta,sigma,hd,hQ⟩ := horbit
  apply (boundary_game_value_eq_iff_lower U hU).mpr
  intro i hi
  have h01 : pairEmbedding i 0 ≠ pairEmbedding i 1 := by
    intro hh
    have hh' := pairEmbedding_injective i hh
    exact Fin.zero_ne_one hh'
  have hxy : sigma (pairEmbedding i 0) ≠ sigma (pairEmbedding i 1) := by
    intro hh
    exact h01 (sigma.injective hh)
  rw [hQ,signed_image_block_det _ delta sigma hd] at hi
  have hcan := canonical_two_coordinate_payoff _ _ hxy hi
  unfold boundaryInverseTrace
  rw [hQ,signed_image_block_inverse_trace _ delta sigma hd,hcan]

theorem maximizing_frame_signed_orbit_iff (U : BoundaryFrame) (hU : U.transpose*U=1) :
    boundaryGameValue U hU=gamma ↔ SignedCoordinateOrbit (boundaryProjector U) :=
  ⟨maximizing_frame_signed_orbit U hU,signed_orbit_frame_maximizes U hU⟩

def signedRowPermFrame (U : BoundaryFrame) (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4)) : BoundaryFrame :=
  fun i j => delta i*U (sigma i) j

theorem signedRowPermFrame_orthonormal (U : BoundaryFrame) (hU : U.transpose*U=1)
    (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4)) (hd : ∀ i,delta i^2=1) :
    (signedRowPermFrame U delta sigma).transpose*signedRowPermFrame U delta sigma=1 := by
  have hperm := rowPermFrame_orthonormal U hU sigma
  ext i j
  change (∑ k : Fin 4, (delta k*U (sigma k) i)*(delta k*U (sigma k) j)) = _
  calc
    _ = ∑ k : Fin 4, U (sigma k) i*U (sigma k) j := by
      apply Finset.sum_congr rfl
      intro k hk
      have hh := hd k
      calc
        (delta k*U (sigma k) i)*(delta k*U (sigma k) j) = delta k^2*(U (sigma k) i*U (sigma k) j) := by ring
        _ = U (sigma k) i*U (sigma k) j := by rw [hh,one_mul]
    _ = (1 : Mat2) i j := congrArg (fun A : Mat2 => A i j) hperm

theorem signedRowPermFrame_projector (U : BoundaryFrame) (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4)) :
    boundaryProjector (signedRowPermFrame U delta sigma)=signedCoordinateImage delta sigma (boundaryProjector U) := by
  ext i j
  norm_num [boundaryProjector,signedRowPermFrame,signedCoordinateImage,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem boundaryProjectorMaximizers_eq_signedOrbit :
    boundaryProjectorMaximizers={Q : Mat4 | SignedCoordinateOrbit Q} := by
  ext Q
  constructor
  · rintro ⟨U,hU,rfl⟩
    exact maximizing_frame_signed_orbit U.val U.property hU
  · rintro ⟨delta,sigma,hd,hQ⟩
    let W := signedRowPermFrame canonicalBoundaryFrame delta sigma
    have hW : W.transpose*W=1 :=
      signedRowPermFrame_orthonormal _ canonical_boundary_frame_orthonormal delta sigma hd
    have hQW : boundaryProjector W=Q := by rw [signedRowPermFrame_projector]; exact hQ.symm
    have horbit : SignedCoordinateOrbit (boundaryProjector W) := ⟨delta,sigma,hd,by rw [signedRowPermFrame_projector]⟩
    have hmax := signed_orbit_frame_maximizes W hW horbit
    exact ⟨⟨W,hW⟩,hmax,hQW⟩

#print axioms signed_orbit_frame_maximizes
#print axioms maximizing_frame_signed_orbit_iff
#print axioms boundaryProjectorMaximizers_eq_signedOrbit

end PriceOfChoosingTwo
