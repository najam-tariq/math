module

public import Witness.UnitChartSpan

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q p : ℕ} {v u x y w : Vec K n}

variable [Finite K]

theorem realize (G : Vec K n → Vec K n) (hg : ∀ x y, pair (G x) (G y)=pair x y) :
    ∃ g : U K n, ∀ x, g.val *ᵥ x=G x := by
  have hi : Function.Injective G := by
    intro x y h
    exact pair_ext (fun z => by rw [←hg,←hg y,h])
  have hs := ((Nat.bijective_iff_injective_and_card G).mpr ⟨hi,rfl⟩).2
  have extG (x y : Vec K n) (hh : ∀ z, pair x (G z)=pair y (G z)) : x=y := by
    apply pair_ext
    intro z
    obtain ⟨w,rfl⟩ := hs z
    exact hh w
  let L : Vec K n →ₗ[K] Vec K n := {
    toFun := G
    map_add' := fun x y => extG _ _ fun z => by rw [hg,left_add,left_add,hg,hg]
    map_smul' := fun c x => extG _ _ fun z => by
      change pair (G (c • x)) (G z)=pair (c • G x) (G z)
      rw [hg,left_smul,left_smul,hg] }
  have hl (x) : L.toMatrix' *ᵥ x=G x := LinearMap.toMatrix'_mulVec L x
  exact ⟨⟨L.toMatrix',mat_unitary _ (fun x y => by rw [hl,hl,hg])⟩,hl⟩

#print axioms realize

end
end HS.AlmostSimple.Hermitian
