module

public import Witness.SymplecticRoot
public import Witness.SocleOuter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.BinarySp
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F V] (B : Form V)

theorem pairing_ext {x y : V} (h : ∀ z, B.pair x z=B.pair y z) : x=y := by
  apply same_of_sum
  apply B.nondeg
  intro z
  rw [map_add,LinearMap.add_apply,h,twice]

theorem all_inner [Finite V] (hn : 64≤Nat.card V) (f : MulAut (sp B)) :
    ∃ g : sp B, MulAut.conj g=f := by
  choose u hu using root_image B hn f
  have hi : Function.Injective u := by
    intro x y h
    exact tr_inj B (f.injective (by rw [hu,hu,h]))
  have hb := (Nat.bijective_iff_injective_and_card u).mpr ⟨hi,rfl⟩
  have he (x y : V) : B.pair (u x) (u y)=B.pair x y := by
    have h0 : B.pair (u x) (u y)=0 ↔ B.pair x y=0 := by
      rw [←tr_comm,←tr_comm,←hu,←hu]
      exact ⟨fun h => f.injective (by rw [map_mul,map_mul,h.eq]),fun h => h.map f⟩
    by_cases h : B.pair x y=0
    · exact (h0.mpr h).trans h.symm
    exact ((bits _).resolve_left (mt h0.mp h)).trans ((bits _).resolve_left h).symm
  have ha (x y : V) : u (x+y)=u x+u y := by
    apply pairing_ext B
    intro z
    obtain ⟨w,rfl⟩ := hb.2 z
    simp only [he,map_add,LinearMap.add_apply]
  have hz : u 0=0 := tr_inj B (by rw [←hu,tr_zero,map_one])
  let g : sp B := ⟨{ Equiv.ofBijective u hb with
      map_add' := ha
      map_smul' := by
        intro c x
        change u (c • x)=c • u x
        rcases bits c with rfl|rfl <;> simp [hz] },he⟩
  have hact (x) : g.val x=u x := rfl
  refine ⟨g,?_⟩
  apply MulEquiv.ext
  intro t
  apply sp_ext B
  intro z
  obtain ⟨x,rfl⟩ := g.val.surjective z
  rw [MulAut.conj_apply,act_mul,act_mul,act_inv,hact,hact]
  apply tr_inj B
  rw [←hu,←conj_tr,map_mul,map_mul,map_inv,hu,conj_tr]

#print axioms all_inner

end
end HS.AlmostSimple.BinarySp
