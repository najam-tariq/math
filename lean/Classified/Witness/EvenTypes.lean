module

public import Witness.EvenRadical

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] [Finite V] [Finite K] {v w u : V}

omit [CharP K 2] [Finite K] in
theorem ev_reverse (g : sp B) (F : MulAut (sp B))
    (h : ∀ a, Commute a (F g) → Commute a g) :
    ∀ a, Commute a g → Commute a (F g) := by
  let C := {a : sp B // Commute a g}
  let j : C → C := fun a => ⟨F a.val,h _ (a.property.map F)⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (F.injective (congrArg Subtype.val e))
  intro a ha
  obtain ⟨b,hb⟩ := ((Nat.bijective_iff_injective_and_card j).mpr ⟨hj,rfl⟩).2 ⟨a,ha⟩
  have he : F b.val=a := congrArg Subtype.val hb
  rw [←he]
  exact b.property.map F

theorem ev_recognize (hv : v≠0) (hw : B.pair v w=0) {t : K} (ht : t≠0)
    (F : MulAut (sp B)) (he : F (tr B v 1)=tr B v t * shear B v w) :
    ∃ y, F (tr B v 1)=tr B y 1 := by
  have hr := ev_reverse B (tr B v 1) F (by
    rw [he]
    exact fun a ha => (ev_fix B a v).mpr (ev_detect B hw ht a ha))
  obtain ⟨a,ha⟩ := fixed_perp B (g:=F (tr B v 1)) hv (by
    intro z hz
    exact (ev_fix B _ _).mp (hr _ ((ev_comm B v z).mpr hz).symm).symm)
  obtain ⟨b,hb⟩ := evsq a
  exact ⟨b • v,by rw [tr_scale,mul_one,hb,ha]⟩

omit [Finite K] in
theorem ev_image (h : B.pair v u=1) (hd : 2 ∣ Nat.card V) (F : MulAut (sp B)) :
    ∃ x, x≠0 ∧ ∃ w, B.pair v w=0 ∧ ∃ t, F (tr B x 1)=tr B v t*shear B v w := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S,hS⟩ := ((radical_pgroup B 2 v).map F.symm.toMonoidHom).exists_le_sylow
  obtain ⟨x,hx,hfix⟩ := fixed_vector B hd S
  refine ⟨x,hx,ev_central B h _ ?_⟩
  intro a ha
  have hf := hfix (F.symm a) (hS ⟨a,ha,rfl⟩)
  simpa using ((ev_fix B _ _).mpr hf).symm.map F

#print axioms ev_recognize
#print axioms ev_image

end
end HS.AlmostSimple.Polar
