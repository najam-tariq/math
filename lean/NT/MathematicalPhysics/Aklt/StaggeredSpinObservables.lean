import NT.MathematicalPhysics.Aklt.InfiniteFrustrationFree

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

open FiniteTensor

variable {X : Type*} [DecidableEq X]

theorem cartesianInsertion_identity (z : ℕ) :
    cartesianInsertion z none = (1 : Matrix (Fin (z+1)) (Fin (z+1)) ℂ) := by
  ext i j
  simp [cartesianInsertion,occupationSpin,Matrix.one_apply]

private noncomputable def tensorEntries {V : Type*} [Fintype V] (z : ℕ)
    (M : V → Matrix (Fin (z+1)) (Fin (z+1)) ℂ) :
    Matrix (Occupancy V z) (Occupancy V z) ℂ :=
  fun i j => ∏ v, M v (i v) (j v)

private theorem tensorEntries_mul {V : Type*} [Fintype V] [DecidableEq V] (z : ℕ)
    (M N : V → Matrix (Fin (z+1)) (Fin (z+1)) ℂ) :
    tensorEntries z M * tensorEntries z N = tensorEntries z (fun v => M v*N v) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [tensorEntries,Matrix.mul_apply]
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun v k => M v (i v) k * N v k (j v))).symm

theorem cartesianAt_mul_cartesianAt_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    (z : ℕ) (x y : V) (hxy : x≠y) (a b : Fin 3) :
    occupationCartesianOperator (z:=z) (cartesianAt x a) *
      occupationCartesianOperator (z:=z) (cartesianAt y b) =
        occupationCartesianOperator (z:=z) (cartesianPair x y a b) := by
  change tensorEntries z (fun v => cartesianInsertion z (cartesianAt x a v)) *
    tensorEntries z (fun v => cartesianInsertion z (cartesianAt y b v)) =
    tensorEntries z (fun v => cartesianInsertion z (cartesianPair x y a b v))
  rw [tensorEntries_mul]
  apply congrArg (tensorEntries z)
  funext v
  by_cases hv : v=x
  · subst v
    simp [cartesianAt,cartesianPair,hxy,cartesianInsertion_identity]
  · by_cases hw : v=y
    · subst v
      simp [cartesianAt,cartesianPair,hv,cartesianInsertion_identity]
    · simp [cartesianAt,cartesianPair,hv,hw,cartesianInsertion_identity]

/-- The canonical distinct-site two-point insertion is the actual
product of the two singleton observables in the local algebra. -/
theorem cartesianPairObservable_eq_mul (z : ℕ) (x y : X) (hxy : x≠y) (a b : Fin 3) :
    cartesianPairObservable z x y a b =
      observableMul (cartesianObservable z x a) (cartesianObservable z y b) := by
  let T : Finset X := {x,y}
  let p : T := ⟨x,by simp [T]⟩
  let q : T := ⟨y,by simp [T]⟩
  have hpq : p≠q := fun he => hxy (congrArg Subtype.val he)
  rw [show x=p.val from rfl,show y=q.val from rfl,
    cartesianObservable_eq_ofLocal T z p a,cartesianObservable_eq_ofLocal T z q b,
    cartesianPairObservable_eq_ofLocal T z p q a b,observableMul_ofLocal,
    cartesianAt_mul_cartesianAt_eq_pair z p q hpq a b]

theorem observableMul_smul_smul {K : Type*} [Fintype K] [DecidableEq K]
    (a b : ℂ) (A B : AlgebraicObservable X K) :
    observableMul (observableSmul a A) (observableSmul b B) =
      observableSmul (a*b) (observableMul A B) := by
  refine Quotient.inductionOn₂ A B ?_
  intro x y
  apply Quotient.sound
  let T := x.support∪y.support
  refine ⟨T,Subset.rfl,Subset.rfl,?_⟩
  change lift (show T⊆T from Subset.rfl)
      (lift subset_union_left (a • x.value) * lift subset_union_right (b • y.value)) =
    lift (show T⊆T from Subset.rfl)
      ((a*b) • (lift subset_union_left x.value * lift subset_union_right y.value))
  rw [lift_smul,lift_smul,smul_mul_smul]
  rfl

#print axioms observableMul_smul_smul
#print axioms cartesianPairObservable_eq_mul

end AKLT.LocalAlgebra

namespace AKLT.Site

variable {d r : ℕ}

theorem parity_add (w x : Base d) : parity (w+x)=parity w+parity x := by
  simp only [parity,Pi.add_apply,Int.cast_add,Finset.sum_add_distrib]

theorem color_translate (w : Base d) (x : Site d r) : color (translate w x)=parity w+color x := by
  cases x with
  | hub x => exact parity_add w x
  | node x i k b a => cases b <;> simp [translate,color,parity_add,add_assoc]

noncomputable def staggeredSign (x : Site d r) : ℝ := if color x=0 then 1 else -1

noncomputable def translationSign (w : Base d) : ℝ := if parity w=0 then 1 else -1

@[simp] theorem abs_staggeredSign (x : Site d r) : |staggeredSign x|=1 := by
  unfold staggeredSign
  split <;> norm_num

@[simp] theorem translationSign_sq (w : Base d) : translationSign w^2=1 := by
  unfold translationSign
  split <;> norm_num

theorem staggeredSign_translate (w : Base d) (x : Site d r) :
    staggeredSign (translate w x) = translationSign w * staggeredSign x := by
  classical
  unfold staggeredSign translationSign
  rw [color_translate]
  have hz (a : ZMod 2) : a=0 ∨ a=1 := by revert a; decide
  rcases hz (parity w) with hp|hp <;> rcases hz (color x) with hx|hx <;>
    simp [hp,hx]; decide

#print axioms staggeredSign_translate

end AKLT.Site

namespace AKLT.CoarseRegion

open FiniteTensor LocalAlgebra Site

attribute [local instance] siteDecEq

noncomputable def staggeredCartesian (d : ℕ) (x : Site d (8*(d+1))) (a : Fin 3) :
    AlgebraicObservable (Site d (8*(d+1))) (Fin (2*(d+1)+1)) :=
  observableSmul (staggeredSign x:ℂ) (cartesianObservable (2*(d+1)) x a)

noncomputable def staggeredCartesianPair (d : ℕ) (x y : Site d (8*(d+1))) (a b : Fin 3) :
    AlgebraicObservable (Site d (8*(d+1))) (Fin (2*(d+1)+1)) :=
  observableSmul ((staggeredSign x*staggeredSign y : ℝ):ℂ)
    (cartesianPairObservable (2*(d+1)) x y a b)

theorem staggeredCartesianPair_eq_mul (d : ℕ) (x y : Site d (8*(d+1))) (hxy : x≠y)
    (a b : Fin 3) :
    staggeredCartesianPair d x y a b =
      observableMul (staggeredCartesian d x a) (staggeredCartesian d y b) := by
  rw [staggeredCartesianPair,staggeredCartesian,staggeredCartesian,ofReal_mul,
    observableMul_smul_smul,cartesianPairObservable_eq_mul _ _ _ hxy]

theorem frustrationFree_staggered_mean_zero (d : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x : Site d (8*(d+1))) (a : Fin 3) :
    (ω.expect (staggeredCartesian d x a)).re=0 := by
  rw [staggeredCartesian,AlgebraicState.expect_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,frustrationFree_infinite_mean_zero d ω hF x a]
  ring

theorem frustrationFree_staggered_pair_decay (d n : ℕ) (ω : AKLTAlgebraicState d)
    (hF : IsFrustrationFree d ω) (x y : Site d (8*(d+1))) (a b : Fin 3)
    (hdist : hubStepLength (8*(d+1)) * (2+(d+1)*n) < (lattice d (8*(d+1))).dist x y) :
    |(ω.expect (staggeredCartesianPair d x y a b)).re| ≤
      (spinScale (2*(d+1)))^2 * (8 * (1/2 : ℝ)^n) := by
  rw [staggeredCartesianPair,AlgebraicState.expect_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_mul,abs_staggeredSign,abs_staggeredSign,
    one_mul,one_mul]
  exact frustrationFree_infinite_pair_decay d n ω hF x y a b hdist

/-- Translating a staggered spin incurs exactly one common sign,
including translations that exchange the two lattice colors. -/
theorem staggered_expect_pullback_translation (d : ℕ) (ω : AKLTAlgebraicState d) (w : Base d)
    (x : Site d (8*(d+1))) (a : Fin 3) :
    (ω.pullback (translation w).toEquiv).expect (staggeredCartesian d x a) =
      (translationSign w:ℂ) * ω.expect (staggeredCartesian d (translate w x) a) := by
  rw [staggeredCartesian,staggeredCartesian,AlgebraicState.expect_smul,
    AlgebraicState.expect_smul,AlgebraicState.pullback_expect_cartesian]
  change (staggeredSign x:ℂ) * ω.expect (cartesianObservable _ (translate w x) a) =
    (translationSign w:ℂ) * ((staggeredSign (translate w x):ℂ) *
      ω.expect (cartesianObservable _ (translate w x) a))
  have hσ : (translationSign w:ℂ)^2=1 := by exact_mod_cast translationSign_sq w
  rw [staggeredSign_translate,ofReal_mul,←mul_assoc,←mul_assoc,←pow_two,hσ,one_mul]

/-- The two common translation signs cancel in a staggered pair. -/
theorem staggered_pair_expect_pullback_translation (d : ℕ) (ω : AKLTAlgebraicState d) (w : Base d)
    (x y : Site d (8*(d+1))) (a b : Fin 3) :
    (ω.pullback (translation w).toEquiv).expect (staggeredCartesianPair d x y a b) =
      ω.expect (staggeredCartesianPair d (translate w x) (translate w y) a b) := by
  rw [staggeredCartesianPair,staggeredCartesianPair,AlgebraicState.expect_smul,
    AlgebraicState.expect_smul,AlgebraicState.pullback_expect_cartesianPair]
  change ((staggeredSign x*staggeredSign y : ℝ):ℂ) *
      ω.expect (cartesianPairObservable _ (translate w x) (translate w y) a b) =
    ((staggeredSign (translate w x)*staggeredSign (translate w y) : ℝ):ℂ) *
      ω.expect (cartesianPairObservable _ (translate w x) (translate w y) a b)
  rw [staggeredSign_translate,staggeredSign_translate]
  have hσ : (translationSign w * staggeredSign x) * (translationSign w * staggeredSign y) =
      staggeredSign x*staggeredSign y := by
    calc
      _ = translationSign w^2*(staggeredSign x*staggeredSign y) := by ring
      _ = _ := by rw [translationSign_sq,one_mul]
  rw [hσ]

#print axioms staggered_expect_pullback_translation
#print axioms staggered_pair_expect_pullback_translation

#print axioms staggeredCartesianPair_eq_mul
#print axioms frustrationFree_staggered_mean_zero
#print axioms frustrationFree_staggered_pair_decay

end AKLT.CoarseRegion
