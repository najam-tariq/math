import NT.MathematicalPhysics.Aklt.StaggeredSpinObservables

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace AKLT.FiniteTensor

private theorem occupationSpin_raising_adjoint (z : ℕ) :
    (occupationSpin z .raising)ᴴ=occupationSpin z .lowering := by
  ext i j
  by_cases h : j.val=i.val+1 <;> simp [occupationSpin,conjTranspose_apply,h]

private theorem occupationSpin_lowering_adjoint (z : ℕ) :
    (occupationSpin z .lowering)ᴴ=occupationSpin z .raising := by
  rw [←occupationSpin_raising_adjoint,conjTranspose_conjTranspose]

private theorem occupationSpin_longitudinal_adjoint (z : ℕ) :
    (occupationSpin z .longitudinal)ᴴ=occupationSpin z .longitudinal := by
  ext i j
  by_cases he : i=j
  · subst j; simp [occupationSpin,conjTranspose_apply]
  · simp [occupationSpin,conjTranspose_apply,he,Ne.symm he]

theorem cartesianSpin_adjoint (z : ℕ) (a : Fin 3) : (cartesianSpin z a)ᴴ=cartesianSpin z a := by
  have hR (i j) : star (occupationSpin z .raising j i)=occupationSpin z .lowering i j :=
    congrFun (congrFun (occupationSpin_raising_adjoint z) i) j
  have hL (i j) : star (occupationSpin z .lowering j i)=occupationSpin z .raising i j :=
    congrFun (congrFun (occupationSpin_lowering_adjoint z) i) j
  have hHalf : star (1/2:ℂ) = (1/2:ℂ) := by
    simpa only [ofReal_div,ofReal_one,ofReal_ofNat,Complex.star_def] using conj_ofReal (1/2:ℝ)
  have hI : star (I/2) = -(I/2) := by
    rw [star_div₀]
    have ht : star (2:ℂ)=2 := by exact map_natCast (starRingEnd ℂ) 2
    rw [ht,show star I=-I from conj_I,neg_div]
  fin_cases a
  · ext i j
    have he : (cartesianSpin z (0:Fin 3))ᴴ i j =
        star ((1/2:ℂ)*occupationSpin z .raising j i+(1/2:ℂ)*occupationSpin z .lowering j i) := by
      simp [cartesianSpin,conjTranspose_apply]
    change (cartesianSpin z (0:Fin 3))ᴴ i j=cartesianSpin z (0:Fin 3) i j
    rw [he,star_add,StarMul.star_mul,StarMul.star_mul,hHalf,hR,hL]
    simp [cartesianSpin,add_comm,mul_comm]
  · ext i j
    have he : (cartesianSpin z (1:Fin 3))ᴴ i j =
        star (-(I/2)*occupationSpin z .raising j i+(I/2)*occupationSpin z .lowering j i) := by
      norm_num [cartesianSpin,conjTranspose_apply]
    change (cartesianSpin z (1:Fin 3))ᴴ i j=cartesianSpin z (1:Fin 3) i j
    rw [he,star_add,StarMul.star_mul,StarMul.star_mul,star_neg,hI,hR,hL]
    norm_num [cartesianSpin]
    ring
  · simpa [cartesianSpin] using occupationSpin_longitudinal_adjoint z

theorem cartesianInsertion_adjoint (z : ℕ) (a : Option (Fin 3)) :
    (cartesianInsertion z a)ᴴ=cartesianInsertion z a := by
  cases a with
  | none => rw [LocalAlgebra.cartesianInsertion_identity,conjTranspose_one]
  | some a => exact cartesianSpin_adjoint z a

theorem occupationCartesianOperator_adjoint {V : Type*} [Fintype V] {z : ℕ}
    (op : V → Option (Fin 3)) :
    (occupationCartesianOperator (z:=z) op)ᴴ=occupationCartesianOperator op := by
  ext i j
  simp only [occupationCartesianOperator,conjTranspose_apply,Complex.star_def,map_prod]
  exact prod_congr rfl (fun v _ => by
    have h := congrFun (congrFun (cartesianInsertion_adjoint z (op v)) (i v)) (j v)
    exact h)

#print axioms cartesianSpin_adjoint

end AKLT.FiniteTensor

namespace AKLT.LocalAlgebra

open FiniteTensor

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem MatrixState.expect_adjoint (ω : MatrixState I) (A : Matrix I I ℂ) :
    conj (ω.eval A) = ω.eval Aᴴ := by
  have hd := ω.density_positive.isHermitian.eq
  rw [ω.trace_density,ω.trace_density,←Complex.star_def,←trace_conjTranspose,
    conjTranspose_mul,hd,trace_mul_comm]

variable {X : Type*} [DecidableEq X]

theorem cartesianObservable_expect_im_zero (z : ℕ) (ω : AlgebraicState X (Fin (z+1)))
    (x : X) (a : Fin 3) : (ω.expect (cartesianObservable z x a)).im=0 := by
  unfold cartesianObservable
  rw [AlgebraicState.expect_ofLocal]
  apply Complex.conj_eq_iff_im.mp
  have ht := (ω.localState ({x} : Finset X)).expect_adjoint
    (occupationCartesianOperator (z:=z) (fun _ => some a))
  rwa [occupationCartesianOperator_adjoint] at ht

theorem cartesianPairObservable_expect_im_zero (z : ℕ) (ω : AlgebraicState X (Fin (z+1)))
    (x y : X) (a b : Fin 3) : (ω.expect (cartesianPairObservable z x y a b)).im=0 := by
  unfold cartesianPairObservable
  rw [AlgebraicState.expect_ofLocal]
  apply Complex.conj_eq_iff_im.mp
  have ht := (ω.localState ({x,y} : Finset X)).expect_adjoint
    (occupationCartesianOperator (z:=z) (fun v => if v.val=x then some a else some b))
  rwa [occupationCartesianOperator_adjoint] at ht

#print axioms MatrixState.expect_adjoint
#print axioms cartesianObservable_expect_im_zero

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra Site

attribute [local instance] siteDecEq

theorem frustrationFree_infinite_mean_zero_complex (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x : Site d (8*(d+1))) (a : Fin 3) :
    ω.expect (cartesianObservable (2*(d+1)) x a)=0 :=
  Complex.ext (frustrationFree_infinite_mean_zero d ω hF x a)
    (cartesianObservable_expect_im_zero (2*(d+1)) ω x a)

theorem frustrationFree_staggered_mean_zero_complex (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x : Site d (8*(d+1))) (a : Fin 3) :
    ω.expect (staggeredCartesian d x a)=0 := by
  rw [staggeredCartesian,AlgebraicState.expect_smul,frustrationFree_infinite_mean_zero_complex d ω hF x a,
    mul_zero]

theorem frustrationFree_staggered_pair_norm_decay (d n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hdist : hubStepLength (8*(d+1)) * (2+(d+1)*n) < (lattice d (8*(d+1))).dist x y) :
    ‖ω.expect (staggeredCartesianPair d x y a b)‖ ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n) := by
  let z := ω.expect (staggeredCartesianPair d x y a b)
  have hz : z.im=0 := by
    change (ω.expect (staggeredCartesianPair d x y a b)).im=0
    rw [staggeredCartesianPair,AlgebraicState.expect_smul,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,cartesianPairObservable_expect_im_zero,mul_zero,zero_mul,add_zero]
  have he : z=(z.re:ℂ) := Complex.ext (by simp) (by simpa using hz)
  have hn : ‖z‖=|z.re| := by
    calc
      _ = ‖(z.re:ℂ)‖ := congrArg norm he
      _ = _ := by simp [Real.norm_eq_abs]
  change ‖z‖≤_
  rw [hn]
  exact frustrationFree_staggered_pair_decay d n ω hF x y a b hdist

/-- An explicit exponential bound expressed directly as a function
of the integer decorated-graph distance, beyond the two endpoint
allowances. -/
theorem frustrationFree_staggered_decay_in_distance (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hfar : 2 * hubStepLength (8*(d+1)) < (lattice d (8*(d+1))).dist x y) :
    let L := hubStepLength (8*(d+1))
    let D := (lattice d (8*(d+1))).dist x y
    ‖ω.expect (staggeredCartesianPair d x y a b)‖ ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^((D-(2*L+1))/(L*(d+1)))) := by
  dsimp only
  let L := hubStepLength (8*(d+1))
  let D := (lattice d (8*(d+1))).dist x y
  let n := (D-(2*L+1))/(L*(d+1))
  change 2*L<D at hfar
  have hn : n*(L*(d+1)) ≤ D-(2*L+1) := Nat.div_mul_le_self _ _
  have hD : L*(2+(d+1)*n)<D := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (L*(d+1)) n,Nat.mul_comm L 2]
    omega
  exact frustrationFree_staggered_pair_norm_decay d n ω hF x y a b hD

/-- The graph-distance estimate for the product in the algebraic
observable algebra, rather than only for its two-site representative. -/
theorem frustrationFree_staggered_product_norm_decay (d n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hdist : hubStepLength (8*(d+1)) * (2+(d+1)*n) < (lattice d (8*(d+1))).dist x y) :
    ‖ω.expect (observableMul (staggeredCartesian d x a) (staggeredCartesian d y b))‖ ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n) := by
  have hne : x≠y := by
    intro he
    rw [he,SimpleGraph.dist_self] at hdist
    omega
  rw [←staggeredCartesianPair_eq_mul d x y hne a b]
  exact frustrationFree_staggered_pair_norm_decay d n ω hF x y a b hdist

#print axioms frustrationFree_staggered_product_norm_decay
#print axioms frustrationFree_staggered_decay_in_distance
#print axioms frustrationFree_infinite_mean_zero_complex
#print axioms frustrationFree_staggered_pair_norm_decay

end AKLT.CoarseRegion
