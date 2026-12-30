module

public import Witness.ProjectiveFieldSolvable
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {A B : Type} [Group A] [Group B]

abbrev centralProjection (A : Type) [Group A] := QuotientGroup.mk' (Subgroup.center A)

theorem full_derived (h : commutator (A ⧸ Subgroup.center A)=⊤) :
    (commutator A).map (centralProjection A)=⊤ := by
  have hs : Function.Surjective (centralProjection A) := QuotientGroup.mk'_surjective _
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hs]
  exact h

theorem contains_derived {H : Subgroup A} (h : H.map (centralProjection A)=⊤) :
    commutator A ≤ H := by
  have lift (x : A) : ∃ a∈H, ∃ z∈Subgroup.center A, x=a*z := by
    obtain ⟨a,ha,he⟩ := (show centralProjection A x∈H.map (centralProjection A) by rw [h]; trivial)
    exact ⟨a,ha,a⁻¹*x,QuotientGroup.eq.mp he,(mul_inv_cancel_left _ _).symm⟩
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨a,ha,z,hz,rfl⟩ := lift x
  obtain ⟨b,hb,w,hw,rfl⟩ := lift y
  have ez (x : A) := Subgroup.mem_center_iff.mp hz x
  have ew (x : A) := Subgroup.mem_center_iff.mp hw x
  have he : ⁅a*z,b*w⁆=⁅a,b⁆ := by
    rw [commutatorElement_def,commutatorElement_def,mul_assoc,←_root_.mul_inv_rev,
      mul_assoc (a*b),←_root_.mul_inv_rev]
    rw [show a*z*(b*w)=a*b*(z*w) by rw [mul_assoc a z,←mul_assoc z,←ez b,mul_assoc b,←mul_assoc a]]
    rw [show b*w*(a*z)=b*a*(z*w) by rw [mul_assoc b w,←mul_assoc w,←ew a,mul_assoc a,←ew z,←mul_assoc b]]
    group
  rw [he,commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

abbrev Bridge (A : Type) [Group A] := (centralProjection A).comp (commutator A).subtype

theorem bridge_onto (h : commutator (A ⧸ Subgroup.center A)=⊤) :
    Function.Surjective (Bridge A) := by
  intro z
  obtain ⟨x,hx,he⟩ := (show z∈(commutator A).map (centralProjection A) by
    rw [full_derived h]; trivial)
  exact ⟨⟨x,hx⟩,he⟩

theorem bridge_proper (H : Subgroup (commutator A)) (hh : H≠⊤) :
    H.map (Bridge A)≠⊤ := by
  intro he
  have ht : (H.map (commutator A).subtype).map (centralProjection A)=⊤ := by
    rw [Subgroup.map_map]; exact he
  have hc := contains_derived ht
  apply hh
  apply top_unique
  intro x _
  obtain ⟨y,hy,hy'⟩ := hc x.property
  exact (show y=x from Subtype.ext hy') ▸ hy

def restriction (f : A →* B) : commutator A →* commutator B :=
  (f.comp (commutator A).subtype).codRestrict _ (fun x => by
    have hh : (commutator A).map f ≤ commutator B := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact hh ⟨_,x.property,rfl⟩)

abbrev project (B : Type) [Group B] := commutator B ⧸ Subgroup.center (commutator B)
abbrev into (f : A →* B) := (centralProjection (commutator B)).comp (restriction f)

theorem into_nontrivial [Nontrivial (A ⧸ Subgroup.center A)]
    (h : commutator (A ⧸ Subgroup.center A)=⊤)
    (f : A →* B) (hf : Function.Injective f) : ∃ g, into f g≠1 := by
  by_contra! he
  have hc : Subgroup.center (A ⧸ Subgroup.center A)=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,rfl⟩ := bridge_onto h x
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨b,rfl⟩ := bridge_onto h y
    have hz : restriction f a ∈ Subgroup.center (commutator B) :=
      (QuotientGroup.eq_one_iff _).mp (he a)
    have hh := Subgroup.mem_center_iff.mp hz (restriction f b)
    rw [←map_mul,←map_mul]
    exact congrArg (Bridge A) (Subtype.ext (hf (by
      rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
      exact congrArg (fun z : commutator B => z.val) hh)))
  exact top_ne_bot (h.symm.trans ((commutator_eq_bot_iff_center_eq_top _).mpr hc))

theorem degree_transfer [Finite A] [Nontrivial (A ⧸ Subgroup.center A)]
    (h : commutator (A ⧸ Subgroup.center A)=⊤) {m : ℕ}
    (hi : ∀ H : Subgroup (A ⧸ Subgroup.center A), H≠⊤ → m≤H.index)
    (f : A →* B) (hf : Function.Injective f)
    (X : Type) [Finite X] [MulAction (project B) X] [FaithfulSMul (project B) X] : m≤Nat.card X := by
  obtain ⟨g,hg⟩ := into_nontrivial h f hf
  obtain ⟨x,hx⟩ : ∃ x : X, into f g • x≠x := by
    by_contra! he
    exact hg (FaithfulSMul.eq_of_smul_eq_smul fun x => (he x).trans (one_smul _ x).symm)
  letI : MulAction (commutator A) X := MulAction.compHom X (into f)
  let H := MulAction.stabilizer (commutator A) x
  have hh : H≠⊤ := fun e => hx (show g∈H by rw [e]; trivial)
  have hm := hi _ (bridge_proper H hh)
  have hd := H.index_map_dvd (bridge_onto h)
  have he : Nat.card (MulAction.orbit (commutator A) x)=H.index :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (commutator A) x)
  exact (hm.trans (Nat.le_of_dvd (Nat.card_pos (α:=commutator A ⧸ H)) hd)).trans
    (he.symm.trans_le (Nat.card_le_card_of_injective _ Subtype.val_injective))

#print axioms degree_transfer


end
end HS.AlmostSimple.Quadratic
