import PriceOfChoosingTwo.Boundary

/-! New authored finite sign/orbit geometry. Independent statement reviewer
authored this module after the L4 checkpoint; it requires a different reviewer. -/
namespace PriceOfChoosingTwo

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

@[simp] theorem orbit_cons_val_five {α : Type*} (x : α) (u : Fin 5 → α) :
    Matrix.vecCons x u (5 : Fin 6) = u 4 := rfl

def signedWedge (U : BoundaryFrame) (i j : Fin 4) : ℝ :=
  U i 0 * U j 1 - U i 1 * U j 0

theorem projector_wedge_contraction (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (i j : Fin 4) :
    boundaryProjector U i j = ∑ k : Fin 4, signedWedge U i k * signedWedge U j k := by
  have hx : (∑ k : Fin 4, U k 0 ^ 2) = 1 := by
    simpa [Matrix.mul_apply,pow_two] using congrArg (fun A => A 0 0) hU
  have hy : (∑ k : Fin 4, U k 1 ^ 2) = 1 := by
    simpa [Matrix.mul_apply,pow_two] using congrArg (fun A => A 1 1) hU
  have hxy : (∑ k : Fin 4, U k 0 * U k 1) = 0 := by
    simpa [Matrix.mul_apply] using congrArg (fun A => A 0 1) hU
  have hid (k : Fin 4) : signedWedge U i k * signedWedge U j k =
      (U i 0 * U j 0) * U k 1 ^ 2 + (U i 1 * U j 1) * U k 0 ^ 2 -
      (U i 0 * U j 1 + U i 1 * U j 0) * (U k 0 * U k 1) := by
    unfold signedWedge
    ring
  simp_rw [hid]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum,hx,hy,hxy]
  norm_num [Fin.ext_iff,Fin.rev,boundaryProjector, Matrix.mul_apply, Fin.sum_univ_succ]

def minorGram (a b c d e f : ℝ) : Mat4 :=
  !![a^2+b^2+c^2, b*d+c*e, -a*d+c*f, -a*e-b*f;
     b*d+c*e, a^2+d^2+e^2, a*b+e*f, a*c-d*f;
     -a*d+c*f, a*b+e*f, b^2+d^2+f^2, b*c+d*e;
     -a*e-b*f, a*c-d*f, b*c+d*e, c^2+e^2+f^2]

theorem orbit_frame_coordinates (U : BoundaryFrame) :
    U = !![U 0 0,U 0 1;U 1 0,U 1 1;U 2 0,U 2 1;U 3 0,U 3 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem boundary_projector_minorGram (U : BoundaryFrame) (hU : U.transpose * U = 1) :
    boundaryProjector U = minorGram (boundaryMinor U 0) (boundaryMinor U 1)
      (boundaryMinor U 2) (boundaryMinor U 3) (boundaryMinor U 4) (boundaryMinor U 5) := by
  rw [orbit_frame_coordinates U] at hU ⊢
  ext i j
  rw [projector_wedge_contraction _ hU]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,Fin.rev,minorGram, signedWedge, boundaryMinor, pairEmbedding, Fin.sum_univ_succ,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ'] <;> ring

theorem orbit_vector_coordinates (v : Fin 4 → ℝ) : v = ![v 0,v 1,v 2,v 3] := by
  ext i
  fin_cases i <;> rfl

noncomputable def orbitAlpha : ℝ := boundaryMinor canonicalBoundaryFrame 0
noncomputable def orbitBeta : ℝ := boundaryMinor canonicalBoundaryFrame 4

theorem canonical_boundary_minor_signs (i : Fin 6) :
    boundaryMinor canonicalBoundaryFrame i = ![orbitAlpha,0,orbitAlpha,-orbitAlpha,orbitBeta,orbitAlpha] i := by
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases i <;>
    norm_num [Fin.ext_iff,Fin.rev,orbitAlpha,orbitBeta,boundaryMinor,canonicalBoundaryFrame,pairEmbedding,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ'] <;>
    field_simp [hn] <;> ring

theorem orbit_constant_squares : orbitAlpha^2=boundaryZ ∧ orbitBeta^2=boundaryEta := by
  constructor
  · exact canonical_boundary_frame_squared_minors 0
  · exact canonical_boundary_frame_squared_minors 4

theorem orbit_constants_nonzero : orbitAlpha ≠ 0 ∧ orbitBeta ≠ 0 ∧ boundaryZ ≠ 0 := by
  obtain ⟨hz,he,_,_,_⟩ := boundary_equality_constants
  obtain ⟨ha,hb⟩ := orbit_constant_squares
  constructor
  · intro hh; rw [hh] at ha; norm_num at ha; linarith
  constructor
  · intro hh; rw [hh] at hb; norm_num at hb; linarith
  · exact ne_of_gt hz

def signConjugate (delta : Fin 4 → ℝ) (Q : Mat4) : Mat4 :=
  fun i j => delta i * delta j * Q i j

theorem canonical_projector_explicit :
    boundaryProjector canonicalBoundaryFrame =
    !![2*boundaryZ,orbitAlpha*orbitBeta,2*boundaryZ,-orbitAlpha*orbitBeta;
       orbitAlpha*orbitBeta,2*boundaryZ+boundaryEta,orbitAlpha*orbitBeta,2*boundaryZ;
       2*boundaryZ,orbitAlpha*orbitBeta,2*boundaryZ,-orbitAlpha*orbitBeta;
       -orbitAlpha*orbitBeta,2*boundaryZ,-orbitAlpha*orbitBeta,2*boundaryZ+boundaryEta] := by
  rw [boundary_projector_minorGram _ canonical_boundary_frame_orthonormal]
  simp only [canonical_boundary_minor_signs]
  obtain ⟨hA,hB⟩ := orbit_constant_squares
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,Fin.rev,minorGram,hA,hB,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ'] <;>
    nlinarith only [hA,hB]

theorem zero_edge_sign_lift (a c d e f : ℝ)
    (ha : a^2=boundaryZ) (hc : c^2=boundaryZ) (hd : d^2=boundaryZ)
    (he : e^2=boundaryEta) (hf : f^2=boundaryZ) (hpl : a*f+c*d=0) :
    ∃ delta : Fin 4 → ℝ, (∀ i, delta i ^ 2 = 1) ∧
      minorGram a 0 c d e f = signConjugate delta (boundaryProjector canonicalBoundaryFrame) := by
  obtain ⟨hz,hE,_,_,_⟩ := boundary_equality_constants
  obtain ⟨hA,hB⟩ := orbit_constant_squares
  obtain ⟨hAn,hBn,hzn⟩ := orbit_constants_nonzero
  have hfn : f = -(a*c*d)/boundaryZ := by
    have haf : a*f = -c*d := by linarith only [hpl]
    apply (eq_div_iff hzn).mpr
    calc
      f*boundaryZ = a*(a*f) := by rw [←ha]; ring
      _ = -(a*c*d) := by rw [haf]; ring
  have hcf : c*f = -a*d := by
    rw [hfn]
    field_simp [hzn]
    linear_combination -a*d*hc
  have hdf : d*f = -a*c := by
    rw [hfn]
    field_simp [hzn]
    linear_combination -a*c*hd
  let delta : Fin 4 → ℝ :=
    ![1, c*e/(orbitAlpha*orbitBeta), -a*d/boundaryZ, a*e/(orbitAlpha*orbitBeta)]
  let p := orbitAlpha*orbitBeta
  have hpn : p ≠ 0 := mul_ne_zero hAn hBn
  have hpsq : p^2 = boundaryZ*boundaryEta := by dsimp [p]; rw [mul_pow,hA,hB]
  have hdsq : ∀ i : Fin 4, delta i ^ 2 = 1 := by
    intro i
    fin_cases i
    · norm_num [Fin.ext_iff,Fin.rev,delta]
    · change (c*e/p)^2=1
      rw [div_pow,mul_pow,hc,he,←hpsq]
      exact div_self (pow_ne_zero _ hpn)
    · change (-a*d/boundaryZ)^2=1
      rw [div_pow,mul_pow,neg_sq,ha,hd]
      rw [←pow_two]
      exact div_self (pow_ne_zero _ hzn)
    · change (a*e/p)^2=1
      rw [div_pow,mul_pow,ha,he,←hpsq]
      exact div_self (pow_ne_zero _ hpn)
  have h01 : delta 0*delta 1*p=c*e := by
    change 1*(c*e/p)*p=c*e
    simp [div_mul_cancel₀ _ hpn]
  have h02 : delta 0*delta 2*(2*boundaryZ)= -2*a*d := by
    change 1*(-a*d/boundaryZ)*(2*boundaryZ)= -2*a*d
    field_simp [hzn] <;> ring
  have h03 : delta 0*delta 3*(-p)= -a*e := by
    change 1*(a*e/p)*(-p)= -a*e
    field_simp [hpn] <;> ring
  have h12 : delta 1*delta 2*p=e*f := by
    change (c*e/p)*(-a*d/boundaryZ)*p=e*f
    rw [hfn]
    field_simp [hpn,hzn] <;> ring
  have h13 : delta 1*delta 3*(2*boundaryZ)=2*a*c := by
    change (c*e/p)*(a*e/p)*(2*boundaryZ)=2*a*c
    have hratio : e^2*boundaryZ/p^2 = 1 := by
      rw [he,hpsq]
      field_simp
    calc
      (c*e/p)*(a*e/p)*(2*boundaryZ) = (2*a*c)*(e^2*boundaryZ/p^2) := by
        field_simp [hpn] <;> ring
      _ = 2*a*c := by rw [hratio]; ring
  have h23 : delta 2*delta 3*(-p)=d*e := by
    change (-a*d/boundaryZ)*(a*e/p)*(-p)=d*e
    field_simp [hpn,hzn]
    linear_combination d*e*ha
  dsimp only [p] at h01 h03 h12 h23
  clear_value delta
  refine ⟨delta,hdsq,?_⟩
  rw [canonical_projector_explicit]
  have hs0 := hdsq 0
  have hs1 := hdsq 1
  have hs2 := hdsq 2
  have hs3 := hdsq 3
  rw [orbit_vector_coordinates delta]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,Fin.rev,minorGram,signConjugate,ha,hc,hd,he,hf,hcf,hdf,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
  · linear_combination -(2*boundaryZ)*hs0
  · linear_combination -h01
  · linear_combination -h02
  · linear_combination h03
  · linear_combination -h01
  · linear_combination -(2*boundaryZ+boundaryEta)*hs1
  · linear_combination -h12
  · linear_combination -h13
  · linear_combination -h02
  · linear_combination -h12
  · linear_combination -(2*boundaryZ)*hs2
  · linear_combination -h23
  · linear_combination h03
  · linear_combination -h13
  · linear_combination -h23
  · linear_combination -(2*boundaryZ+boundaryEta)*hs3

def orbitRowMap : Fin 6 → Fin 4 → Fin 4
  | 0 => ![0,2,1,3]
  | 1 => ![0,1,2,3]
  | 2 => ![0,1,3,2]
  | 3 => ![1,0,2,3]
  | 4 => ![1,0,3,2]
  | _ => ![2,0,3,1]

theorem orbitRowMap_bijective (i : Fin 6) : Function.Bijective (orbitRowMap i) := by
  fin_cases i <;> decide

noncomputable def orbitRowPerm (i : Fin 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (orbitRowMap i) (orbitRowMap_bijective i)

def rowPermFrame (U : BoundaryFrame) (sigma : Equiv.Perm (Fin 4)) : BoundaryFrame :=
  fun i j => U (sigma i) j

theorem rowPermFrame_orthonormal (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (sigma : Equiv.Perm (Fin 4)) :
    (rowPermFrame U sigma).transpose * rowPermFrame U sigma = 1 := by
  ext i j
  change (∑ k : Fin 4, U (sigma k) i * U (sigma k) j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [Equiv.sum_comp sigma (fun k => U k i * U k j)]
  exact congrArg (fun M => M i j) hU

theorem boundary_projector_rowPerm (U : BoundaryFrame) (sigma : Equiv.Perm (Fin 4)) :
    boundaryProjector (rowPermFrame U sigma) = fun i j => boundaryProjector U (sigma i) (sigma j) := by
  ext i j
  rfl

def orbitPairMap : Fin 6 → Fin 6 → Fin 6
  | 0 => ![1,0,2,3,5,4]
  | 1 => ![0,1,2,3,4,5]
  | 2 => ![0,2,1,4,3,5]
  | 3 => ![0,3,4,1,2,5]
  | 4 => ![0,4,3,2,1,5]
  | _ => ![1,5,3,2,0,4]

theorem orbit_permuted_minor_square (U : BoundaryFrame) (i j : Fin 6) :
    boundaryMinor (rowPermFrame U (orbitRowPerm i)) j ^ 2 = boundaryMinor U (orbitPairMap i j) ^ 2 := by
  rw [orbit_frame_coordinates U]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,Fin.rev,boundaryMinor,rowPermFrame,orbitRowPerm,orbitRowMap,orbitPairMap,
      pairEmbedding,Equiv.ofBijective_apply,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,Matrix.cons_val_succ'] <;> ring

def SquaredBoundaryPatternAt (q : Fin 6 → ℝ) (i : Fin 6) : Prop :=
  ∀ j, q j = if j=i then 0 else if j=i.rev then boundaryEta else boundaryZ

theorem orbit_six_vector_coordinates (v : Fin 6 → ℝ) : v = ![v 0,v 1,v 2,v 3,v 4,v 5] := by
  ext i
  fin_cases i <;> rfl

theorem balanced_pair_values (x y : ℝ) (hh : BoundaryBalanced (max x y) (min x y)) :
    x=boundaryZ ∧ y=boundaryZ := by
  rcases le_total x y with hxy | hyx
  · simpa [BoundaryBalanced,max_eq_right hxy,min_eq_left hxy,and_comm] using hh
  · simpa [BoundaryBalanced,max_eq_left hyx,min_eq_right hyx] using hh

theorem exceptional_pair_values (x y : ℝ) (hh : BoundaryExceptional (max x y) (min x y)) :
    (x=0 ∧ y=boundaryEta) ∨ (y=0 ∧ x=boundaryEta) := by
  rcases le_total x y with hxy | hyx
  · left
    simpa [BoundaryExceptional,max_eq_right hxy,min_eq_left hxy,and_comm] using hh
  · right
    simpa [BoundaryExceptional,max_eq_left hyx,min_eq_right hyx,and_comm] using hh

theorem boundary_sorted_pattern_at_exists (q : Fin 6 → ℝ)
    (hp : BoundarySortedPattern (max (q 0) (q 5)) (min (q 0) (q 5))
      (max (q 1) (q 4)) (min (q 1) (q 4)) (max (q 2) (q 3)) (min (q 2) (q 3))) :
    ∃ i, SquaredBoundaryPatternAt q i := by
  rcases hp with ⟨he0,hb1,hb2⟩ | ⟨hb0,he1,hb2⟩ | ⟨hb0,hb1,he2⟩
  · obtain ⟨h1,h4⟩ := balanced_pair_values _ _ hb1
    obtain ⟨h2,h3⟩ := balanced_pair_values _ _ hb2
    rcases exceptional_pair_values _ _ he0 with ⟨h0,h5⟩ | ⟨h5,h0⟩
    · refine ⟨0,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
    · refine ⟨5,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
  · obtain ⟨h0,h5⟩ := balanced_pair_values _ _ hb0
    obtain ⟨h2,h3⟩ := balanced_pair_values _ _ hb2
    rcases exceptional_pair_values _ _ he1 with ⟨h1,h4⟩ | ⟨h4,h1⟩
    · refine ⟨1,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
    · refine ⟨4,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
  · obtain ⟨h0,h5⟩ := balanced_pair_values _ _ hb0
    obtain ⟨h1,h4⟩ := balanced_pair_values _ _ hb1
    rcases exceptional_pair_values _ _ he2 with ⟨h2,h3⟩ | ⟨h3,h2⟩
    · refine ⟨2,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']
    · refine ⟨3,?_⟩
      unfold SquaredBoundaryPatternAt
      rw [orbit_six_vector_coordinates q]
      intro j
      fin_cases j <;> norm_num [Fin.ext_iff,Fin.rev,h0,h1,h2,h3,h4,h5,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']

theorem orbit_permutation_normalizes_pattern (U : BoundaryFrame) (i : Fin 6)
    (hp : SquaredBoundaryPatternAt (fun j => boundaryMinor U j ^ 2) i) (j : Fin 6) :
    boundaryMinor (rowPermFrame U (orbitRowPerm i)) j ^ 2 =
      ![boundaryZ,0,boundaryZ,boundaryZ,boundaryEta,boundaryZ] j := by
  rw [orbit_permuted_minor_square]
  have hh := hp (orbitPairMap i j)
  change boundaryMinor U (orbitPairMap i j)^2 = _ at hh
  rw [hh]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff,Fin.rev,orbitPairMap,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val_succ']

def signedCoordinateImage (delta : Fin 4 → ℝ) (sigma : Equiv.Perm (Fin 4)) (Q : Mat4) : Mat4 :=
  fun i j => delta i * delta j * Q (sigma i) (sigma j)

def SignedCoordinateOrbit (Q : Mat4) : Prop :=
  ∃ delta : Fin 4 → ℝ, ∃ sigma : Equiv.Perm (Fin 4),
    (∀ i, delta i ^ 2 = 1) ∧ Q = signedCoordinateImage delta sigma (boundaryProjector canonicalBoundaryFrame)

theorem real_sign_of_square_one (x : ℝ) (hh : x^2=1) : x=1 ∨ x= -1 := by
  have hp : (x-1)*(x+1)=0 := by nlinarith only [hh]
  rcases mul_eq_zero.mp hp with h | h
  · left; linarith only [h]
  · right; linarith only [h]

theorem maximizing_frame_signed_orbit (U : BoundaryFrame) (hU : U.transpose * U = 1)
    (hmax : boundaryGameValue U hU = gamma) : SignedCoordinateOrbit (boundaryProjector U) := by
  have hp := (boundary_frame_equality_iff U hU).mp hmax
  obtain ⟨i,hi⟩ := boundary_sorted_pattern_at_exists (fun j => boundaryMinor U j ^ 2) hp
  let sigma := orbitRowPerm i
  let W := rowPermFrame U sigma
  have hW : W.transpose * W = 1 := rowPermFrame_orthonormal U hU sigma
  have hq (j : Fin 6) : boundaryMinor W j ^ 2 =
      ![boundaryZ,0,boundaryZ,boundaryZ,boundaryEta,boundaryZ] j :=
    orbit_permutation_normalizes_pattern U i hi j
  have h0 : boundaryMinor W 0 ^ 2 = boundaryZ := hq 0
  have h1 : boundaryMinor W 1 = 0 := by have hh := hq 1; norm_num at hh; nlinarith only [hh]
  have h2 : boundaryMinor W 2 ^ 2 = boundaryZ := by simpa [Matrix.cons_val_two] using hq 2
  have h3 : boundaryMinor W 3 ^ 2 = boundaryZ := by simpa [Matrix.cons_val_three] using hq 3
  have h4 : boundaryMinor W 4 ^ 2 = boundaryEta := by simpa [Matrix.cons_val_four] using hq 4
  have h5 : boundaryMinor W 5 ^ 2 = boundaryZ := by simpa using hq 5
  have hpl : boundaryMinor W 0 * boundaryMinor W 5 + boundaryMinor W 2 * boundaryMinor W 3 = 0 := by
    have hh := boundary_minors_plucker W
    simpa only [h1,zero_mul,sub_zero] using hh
  obtain ⟨delta,hdelta,hlift⟩ := zero_edge_sign_lift
    (boundaryMinor W 0) (boundaryMinor W 2) (boundaryMinor W 3)
    (boundaryMinor W 4) (boundaryMinor W 5) h0 h2 h3 h4 h5 hpl
  have hQW : boundaryProjector W = signConjugate delta (boundaryProjector canonicalBoundaryFrame) := by
    rw [boundary_projector_minorGram W hW,h1]
    exact hlift
  refine ⟨(fun j => delta (sigma.symm j)),sigma.symm,(fun j => hdelta (sigma.symm j)),?_⟩
  ext j k
  have hh := congrArg (fun Q => Q (sigma.symm j) (sigma.symm k)) hQW
  change boundaryProjector (rowPermFrame U sigma) (sigma.symm j) (sigma.symm k) = _ at hh
  rw [boundary_projector_rowPerm] at hh
  simpa only [Equiv.apply_symm_apply,signConjugate,signedCoordinateImage] using hh

def finiteCoordinateSigns (bits : Fin 4 → Bool) : Fin 4 → ℝ :=
  fun i => if bits i then 1 else -1

noncomputable def canonicalSignedOrbitSet : Set Mat4 :=
  Set.range (fun p : (Fin 4 → Bool) × Equiv.Perm (Fin 4) =>
    signedCoordinateImage (finiteCoordinateSigns p.1) p.2 (boundaryProjector canonicalBoundaryFrame))

theorem signedCoordinateOrbit_iff_mem (Q : Mat4) :
    SignedCoordinateOrbit Q ↔ Q ∈ canonicalSignedOrbitSet := by
  classical
  constructor
  · rintro ⟨delta,sigma,hdelta,rfl⟩
    let bits : Fin 4 → Bool := fun i => decide (delta i = 1)
    have hs : finiteCoordinateSigns bits = delta := by
      ext i
      rcases real_sign_of_square_one (delta i) (hdelta i) with hi | hi
      · norm_num [finiteCoordinateSigns,bits,hi]
      · norm_num [finiteCoordinateSigns,bits,hi]
    refine ⟨(bits,sigma),?_⟩
    change signedCoordinateImage (finiteCoordinateSigns bits) sigma (boundaryProjector canonicalBoundaryFrame) = _
    rw [hs]
  · rintro ⟨⟨bits,sigma⟩,rfl⟩
    refine ⟨finiteCoordinateSigns bits,sigma,?_,rfl⟩
    intro i
    cases h : bits i <;> norm_num [Fin.ext_iff,Fin.rev,finiteCoordinateSigns,h]

theorem canonicalSignedOrbitSet_finite : canonicalSignedOrbitSet.Finite := Set.finite_range _

#print axioms signedCoordinateOrbit_iff_mem
#print axioms canonicalSignedOrbitSet_finite
#print axioms maximizing_frame_signed_orbit
#print axioms projector_wedge_contraction
#print axioms boundary_projector_minorGram
#print axioms zero_edge_sign_lift

end PriceOfChoosingTwo
