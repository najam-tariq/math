module

public import Witness.QuadWalk

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K D G : Type} [Field K] [AddCommGroup D] [Group G]

structure System (K D G : Type) [Field K] [AddCommGroup D] [Group G] where
  T : K → G
  W : D × D → G
  fee : D × D → D × D → K
  add : ∀ r s, T (r+s)=T r*T s
  zero : T 0=1
  idle : W 0=1
  comm : ∀ t x, Commute (T t) (W x)
  combine : ∀ x y, W x*W y=T (fee x y)*W (x+y)
  B : D × D → D × D →+ K
  eval : ∀ x y, B x y=fee x y-fee y x
  sub : ∀ x y z, B (x-y) z=B x z-B y z
  onto : ∀ x, x≠0 → Function.Surjective (B x)
  ne : T 1≠1

variable (S : System K D G) {X : Type} [MulAction G X] (a : X)

def fixedCenter : AddSubgroup K where
  carrier := {t | S.T t • a=a}
  zero_mem' := by change S.T 0 • a=a; rw [S.zero,one_smul]
  add_mem' := by
    intro t r ht hr
    change S.T (t+r) • a=a
    rw [S.add,SemigroupAction.mul_smul,show S.T r • a=a from hr]
    exact ht
  neg_mem' := by
    intro t ht
    change S.T (-t) • a=a
    conv_lhs => rhs; rw [←show S.T t • a=a from ht]
    rw [←SemigroupAction.mul_smul,←S.add,neg_add_cancel,S.zero,one_smul]

theorem combine {x y : D × D} {r s : K} (hx : S.W x • a=S.T r • a)
    (hy : S.W y • a=S.T s • a) :
    S.W (x+y) • a=S.T (s+r-S.fee x y) • a := by
  apply MulAction.injective (S.T (S.fee x y))
  dsimp only
  rw [←SemigroupAction.mul_smul,←S.combine,SemigroupAction.mul_smul,hy,
    ←SemigroupAction.mul_smul,←(S.comm s x).eq,SemigroupAction.mul_smul,hx,
    ←SemigroupAction.mul_smul,←S.add,←SemigroupAction.mul_smul,←S.add,add_sub_cancel]

def labels : AddSubgroup (D × D) where
  carrier := {x | ∃ r, S.W x • a=S.T r • a}
  zero_mem' := ⟨0,by rw [S.idle,S.zero,one_smul]⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨_,combine S a hr hs⟩
  neg_mem' := by
    rintro x ⟨r,hr⟩
    refine ⟨S.fee (-x) x-r,?_⟩
    apply MulAction.injective (S.T r)
    dsimp only
    rw [←SemigroupAction.mul_smul,(S.comm r _).eq,SemigroupAction.mul_smul,←hr,
      ←SemigroupAction.mul_smul,S.combine,neg_add_cancel,S.idle,mul_one,
      ←SemigroupAction.mul_smul,←S.add,add_sub_cancel]

theorem fee_fixed {x y : D × D} (hx : x∈labels S a) (hy : y∈labels S a) :
    S.B x y∈fixedCenter S a := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  have he := combine S a hr hs
  have hh := combine S a hs hr
  rw [add_comm y,add_comm r s,he] at hh
  change S.T (S.B x y) • a=a
  apply MulAction.injective (S.T (s+r-S.fee x y))
  dsimp only
  rw [←SemigroupAction.mul_smul,←S.add,S.eval,
    show s+r-S.fee x y+(S.fee x y-S.fee y x)=s+r-S.fee y x by abel,hh]

#print axioms fee_fixed

end
end HS.AlmostSimple.Quadratic
