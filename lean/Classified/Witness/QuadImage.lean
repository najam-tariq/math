module

public import Witness.QuadFixedFlat

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


variable [Finite K] [Finite E]

theorem image_flat (h : TwoPairs Q) (hr : Regular Q)
    (F : MulAut (project (orth (plane Q)))) :
    ∃ P : Subgroup (Omega (plane Q)), P.map (bar (plane Q))=(pointGroup Q h).map F.toMonoidHom ∧
      IsPGroup (ringChar K) P ∧ ∃ W : Submodule K (PlaneSpace K E), W≠⊥ ∧
        ∀ v, v∈W ↔ v∈fixedSpace (plane Q) P ∧ plane Q v=0 := by
  let p := ringChar K
  letI := Fintype.ofFinite K
  obtain ⟨l,hl,n,hlp,hn⟩ := FiniteField.card' K
  have he : p=l := ringChar.eq K l
  letI : CharP K p := he.symm ▸ hl
  letI : Fact p.Prime := ⟨he.symm ▸ hlp⟩
  have hk : p ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card,hn,he]
    exact dvd_pow_self _ n.ne_zero
  have hd : p ∣ Nat.card E := by
    obtain ⟨x,b,_,_,_,_,hx,_⟩ := h
    have hx0 : x≠0 := by intro e; simp [e] at hx
    let j : K →+ E := ⟨⟨fun c => c • x,zero_smul _ _⟩,fun a b => add_smul a b x⟩
    exact hk.trans (AddSubgroup.card_dvd_of_injective j (smul_left_injective K hx0))
  obtain ⟨P,hp,hm⟩ := group_lift (bar (plane Q)) (QuotientGroup.mk'_surjective _)
    _ ((point_primary Q h p).map F.toMonoidHom)
  have hc : SelfCentral (plane Q) P := by
    unfold SelfCentral
    rw [hm]
    exact self_image F _ (point_self_central Q h p)
  obtain ⟨W,hw⟩ := fixed_flat Q h hr hd P hp hc
  obtain ⟨x,hx,hq,hne⟩ := fixed_null Q hk hd P hp
  refine ⟨P,hm,hp,W,?_,hw⟩
  intro hb
  have ht := (hw x).mpr ⟨hx,hq⟩
  rw [hb,Submodule.mem_bot] at ht
  exact hne ht

#print axioms image_flat

end
end HS.AlmostSimple.Quadratic
