module
public import Bridge.LayerPairs
import all Bridge.Directions
public import Bridge.Power

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.Blueprint OrbitDifference
open HS.AlmostSimple
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {τ : Tag} {d : ℕ} (w : Frame τ d)
variable {K : Type} [Field K]

theorem Frame.central_conjugate (a b : Multiplicative K) (ha : a ≠ 1) (hb : b ≠ 1) :
    IsConj (point K w.z a) (point K w.z b) := by
  have ha0 : a.toAdd ≠ 0 := fun h => ha (Multiplicative.toAdd.injective h)
  have hb0 : b.toAdd ≠ 0 := fun h => hb (Multiplicative.toAdd.injective h)
  let t := Units.mk0 (b.toAdd / a.toAdd) (div_ne_zero hb0 ha0)
  let g : adjointGroup τ K := ⟨torusElt τ K w.k t,torusElt_mem_adjointGroup _ _⟩
  refine isConj_iff.mpr ⟨g,Subtype.ext ?_⟩
  change torusElt τ K w.k t * pinnedX τ K w.z a.toAdd * (torusElt τ K w.k t)⁻¹ =
    pinnedX τ K w.z b.toAdd
  rw [root_torus_conjugation w.k w.hz, w.scalar, zpow_one, Units.val_mk0,div_mul_cancel₀ _ ha0]

variable [Finite K]

theorem Frame.degree (h : ∀ i, (w.factor i : K) ≠ 0)
    (X : Type) [Finite X] [MulAction (adjointGroup τ K) X] [FaithfulSMul (adjointGroup τ K) X] :
    (Nat.card K)^(d+1) ≤ Nat.card X := by
  classical
  letI := Fintype.ofFinite (Multiplicative K)
  let s := (w.directions h).slice
  have hv : s.v = point K w.z := rfl
  have ht : ∃ z, s.v z ≠ 1 := by
    obtain ⟨z,hz⟩ := exists_ne (1:Multiplicative K)
    rw [hv]
    exact ⟨z,fun he => hz (point_inj K w.z (he.trans (map_one _).symm))⟩
  have hn : Nat.card (Multiplicative K) = Nat.card K := Nat.card_congr Multiplicative.toAdd
  have hm : Nat.card (Fin d → Multiplicative K) * Nat.card (Multiplicative K) =
      (Nat.card K)^(d+1) := by rw [Nat.card_fun,Nat.card_fin,hn,pow_succ]
  rw [←hm]
  apply uniform X s ht
  · rw [hm,hn]
    have hc := (Nat.coprime_self_sub_right (show 1 ≤ Nat.card K from Nat.card_pos)).mpr
      (Nat.coprime_one_right _)
    exact hc.pow_left _
  · rw [hv]
    exact w.central_conjugate

theorem Frame.index {S : Type} [Group S] [IsSimpleGroup S] [Finite S]
    (e : S ≃* adjointGroup τ K) (h : ∀ i, (w.factor i : K) ≠ 0)
    (H : Subgroup S) (hne : H ≠ ⊤) :
    (Nat.card K)^(d+1) ≤ H.index := by
  letI : MulAction (adjointGroup τ K) (S ⧸ H) := MulAction.compHom _ e.symm.toMonoidHom
  letI : FaithfulSMul (adjointGroup τ K) (S ⧸ H) :=
    ⟨fun hv => e.symm.injective (cosetAction_injective_of_simple H hne (Equiv.ext hv))⟩
  exact w.degree h (S ⧸ H)

include w in
theorem Frame.untwisted {S : Type} [Group S] [IsSimpleGroup S] [Finite S] {q : ℕ}
    (hs : UntwistedChevalleyModel S τ q)
    (ht : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (H : Subgroup S) (hne : H ≠ ⊤) : q^(d+1) ≤ H.index := by
  obtain ⟨F,_,_,hF,⟨e⟩⟩ := nonempty_mulEquiv_adjointGroup τ hs
  rw [← hF]
  exact w.index e (w.laced ht) H hne

#print axioms Frame.central_conjugate
#print axioms Frame.degree
#print axioms Frame.index
#print axioms Frame.untwisted
end HS.Classified.Layers
