module

public import Witness.QuadDual

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K D G : Type} [Field K] [AddCommGroup D] [Group G]
variable (S : System K D G) {X : Type} [MulAction G X] (a : X)

theorem label_coset {x y : D × D} {t : K} (he : S.W x • a=S.T t • S.W y • a) :
    QuotientAddGroup.mk' (labels S a) x=QuotientAddGroup.mk' (labels S a) y := by
  apply QuotientAddGroup.eq.mpr
  refine ⟨S.fee (-x) x-t-S.fee (-x) y,?_⟩
  have hh := congrArg (fun z : X => S.W (-x) • z) he
  try dsimp only at hh
  rw [←SemigroupAction.mul_smul,S.combine,neg_add_cancel,S.idle,mul_one,←SemigroupAction.mul_smul,
    ←(S.comm t _).eq,SemigroupAction.mul_smul,←SemigroupAction.mul_smul _ (S.W y),S.combine,
    ←SemigroupAction.mul_smul,←mul_assoc,←S.add,SemigroupAction.mul_smul] at hh
  apply MulAction.injective (S.T (t+S.fee (-x) y))
  dsimp only
  rw [←SemigroupAction.mul_smul _ (S.T _),←S.add,show t+S.fee (-x) y+(S.fee (-x) x-t-S.fee (-x) y)=
    S.fee (-x) x by abel]
  exact hh.symm

theorem count_points [Finite K] [Finite D] [Finite X] (ha : S.T 1 • a≠a) :
    2*Nat.card D ≤ Nat.card X := by
  classical
  let L := labels S a
  let M := fixedCenter S a
  have ht : (1:K)∉M := ha
  choose r hr using QuotientAddGroup.mk'_surjective L
  let f : Bool × ((D × D) ⧸ L) → X := fun z =>
    S.T (if z.1 then 1 else 0) • S.W (r z.2) • a
  have h1 (b c : K) (x y : D × D)
      (h : S.T b • S.W x • a=S.T c • S.W y • a) :
      QuotientAddGroup.mk' L x=QuotientAddGroup.mk' L y := by
    apply label_coset S a (t:= -b+c)
    rw [S.add,SemigroupAction.mul_smul,←h,←SemigroupAction.mul_smul,←S.add,neg_add_cancel,S.zero,one_smul]
  have hi : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ he
    have eq := h1 (if b then 1 else 0) (if c then 1 else 0) (r x) (r y) he
    rw [hr,hr] at eq
    subst y
    cases b <;> cases c <;> first | rfl | simp [f,S.zero] at he
    · apply False.elim
      apply ha
      apply MulAction.injective (S.W (r x))
      simpa only [←SemigroupAction.mul_smul,←(S.comm _ _).eq] using he.symm
    apply False.elim
    apply ha
    apply MulAction.injective (S.W (r x))
    simpa only [←SemigroupAction.mul_smul,←(S.comm _ _).eq] using he
  have hh := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide] at hh
  exact (Nat.mul_le_mul_left _ (label_index S a ht)).trans hh

#print axioms count_points

end
end HS.AlmostSimple.Quadratic
