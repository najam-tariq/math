module

public import Witness.UnitRealize

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem extend (h : FieldSize K q) (hv : lengthSq v=0) (hne : v≠0)
    (hw : lengthSq w=0) (f : Vec K n → Vec K n)
    (hf : ∀ x, On v x → On w (f x))
    (he : ∀ x y, On v x → On v y → pair (f x) (f y)=pair x y) :
    ∃ g : U K n, g.val *ᵥ v=w ∧ ∀ x, On v x → g.val *ᵥ x=f x := by
  obtain ⟨u,hu⟩ := chart_partner h hv hne
  choose a b hab using cover_chart h hv hu
  let r := fun x => x+a x • u+b x • v
  let G := fun x => f (r x)-a x • f u-b x • w
  have hp (x y) (hy : On v y) : pair (G x) (f y)=pair x y := by
    unfold G
    rw [left_sub,left_sub,left_smul,left_smul,he _ _ (hab x) hy,he _ _ hu hy,(hf _ hy).2]
    rw [left_add,left_add,left_smul,left_smul,hy.2]
    ring
  have hh (x) : pair (G x) w=pair x v := by
    apply sym_pair
    unfold G
    rw [right_sub,right_sub,right_smul,right_smul,(hf _ (hab x)).2,(hf _ hu).2,
      show pair w w=0 from hw]
    have ht := (hab x).2
    rw [right_add,right_smul,right_add,right_smul,hu.2,show pair v v=0 from hv] at ht
    linear_combination -ht
  have hg (x y) : pair (G x) (G y)=pair x y := by
    conv_lhs => rhs; unfold G
    rw [right_sub,right_sub,right_smul,right_smul,hp _ _ (hab y),hp _ _ hu,hh]
    rw [right_add,right_smul,right_add,right_smul]
    ring
  have hs : Function.Surjective G := ((Nat.bijective_iff_injective_and_card G).mpr
    ⟨fun x y e => pair_ext (fun z => by rw [←hg,←hg y,e]),rfl⟩).2
  have extG (x y) (hh : ∀ z, pair (G z) x=pair (G z) y) : x=y := by
    apply pair_ext
    intro z
    obtain ⟨t,rfl⟩ := hs z
    exact sym_pair (hh t)
  obtain ⟨g,heq⟩ := realize G hg
  refine ⟨g,(heq v).trans (extG _ _ (fun z => (hg z v).trans (hh z).symm)),fun x hx => ?_⟩
  exact (heq x).trans (extG _ _ (fun z => (hg z x).trans (hp z x hx).symm))

#print axioms extend

end
end HS.AlmostSimple.Hermitian
