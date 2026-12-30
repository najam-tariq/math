module

public import Bridge.Tits
public import Witness.ExceptionalFamilies
public import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder
import CFSG.ClassicalInvolution.Orders.Ree
import CFSG.ClassicalInvolution.Orders.Twisted

public section
namespace HS.Classified
open CFSG.Open CFSG.Blueprint HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

@[expose] def Actual (S : Type) [Group S] (e : ExceptionalFamily) (p f : ℕ) : Prop :=
  match e with
  | .suzuki => SuzukiModel S p f
  | .ree => ReeTitsModel S .twistedG2 p f
  | .f4Twisted => ReeTitsModel S .twistedF4 p f
  | .g2 => ChevalleyExceptionalModel S .G2 p f
  | .f4 => ChevalleyExceptionalModel S .F4 p f
  | .e6 => ChevalleyExceptionalModel S .E6 p f
  | .e7 => ChevalleyExceptionalModel S .E7 p f
  | .e8 => ChevalleyExceptionalModel S .E8 p f
  | .e6Twisted => ChevalleyExceptionalModel S .twistedE6 p f
  | .d4Twisted => ChevalleyExceptionalModel S .trialityD4 p f

variable {S : Type} [Group S] {p f : ℕ}

theorem exceptional_cases (h : ExceptionalRep S) :
    (∃ p f : ℕ, ReeTitsModel S .Tits p f) ∨
      ∃ e p f, Actual S e p f := by
  rcases h with ⟨t,p,f,ht,h⟩|⟨t,p,f,ht,h⟩|⟨p,f,h⟩
  · simp only [chevalleyExceptionalTags,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr ⟨.g2,p,f,h⟩
    · exact .inr ⟨.f4,p,f,h⟩
    · exact .inr ⟨.e6,p,f,h⟩
    · exact .inr ⟨.e7,p,f,h⟩
    · exact .inr ⟨.e8,p,f,h⟩
    · exact .inr ⟨.e6Twisted,p,f,h⟩
    · exact .inr ⟨.d4Twisted,p,f,h⟩
  · simp only [reeTitsTags,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact .inr ⟨.ree,p,f,h⟩
    · exact .inr ⟨.f4Twisted,p,f,h⟩
    · exact .inl ⟨p,f,h⟩
  · exact .inr ⟨.suzuki,p,f,h⟩

theorem chev_order {t : StatedLieTag} (h : ChevalleyExceptionalModel S t p f) :
    Nat.card S = match t with
      | .G2 => ordG2 (p^f)
      | .F4 => ordF4 (p^f)
      | .E6 => ordE6 (p^f)
      | .E7 => ordE7 (p^f)
      | .E8 => ordE8 (p^f)
      | .twistedE6 => ordTwistedE6 (p^f)
      | .trialityD4 => ordTrialityD4 (p^f)
      | _ => 0 := by
  rcases eq_or_ne p 2 with rfl|hp
  · cases t <;> exact CFSG.Timmesfeld.card_chevalleyExceptionalModel_two h
  · cases t <;> exact CFSG.ClassicalInvolution.card_chevalleyExceptionalModel_of_ne_two hp h

#print axioms exceptional_cases
#print axioms chev_order

theorem parameters {e : ExceptionalFamily} (h : Actual S e p f) :
    admissible e p f ∧ Nat.card S = groupOrder (p^f) e := by
  cases e with
  | suzuki =>
    obtain ⟨rfl,a,ha,hf,hs⟩ := CFSG.GH74.card_of_suzukiModel h
    exact ⟨⟨Nat.prime_two,by omega,by simp,fun _ => ⟨rfl,by omega,by omega⟩⟩,hs⟩
  | ree =>
    obtain ⟨rfl,a,ha,hf,hs⟩ := CFSG.ClassicalInvolution.card_of_reeTitsModel_twistedG2 h
    exact ⟨⟨Nat.prime_three,by omega,by simp,fun _ => ⟨rfl,by omega,by omega⟩⟩,hs⟩
  | f4Twisted =>
    change ReeTitsModel S .twistedF4 p f at h
    have hp : p = 2 := h.1.2.2.2.1
    subst p
    obtain ⟨a,ha,_⟩ := h.2
    have he : 3 ≤ f := h.1.2.2.2.2.2
    exact ⟨⟨Nat.prime_two,by omega,by simp,fun _ => ⟨rfl,he,by omega⟩⟩,
      CFSG.ComponentClassification.CatLeafProof.card_of_reeTitsModel_twistedF4 h⟩
  | g2 =>
    change ChevalleyExceptionalModel S .G2 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,fun _ => h.1.2.2.2,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordG2 (p^f) := chev_order h
    exact ho
  | f4 =>
    change ChevalleyExceptionalModel S .F4 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordF4 (p^f) := chev_order h
    rw [ho,ordF4,groupOrder]
    ac_rfl
  | e6 =>
    change ChevalleyExceptionalModel S .E6 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordE6 (p^f) := chev_order h
    rw [ho,ordE6,groupOrder]
    congr 1
    ac_rfl
  | e7 =>
    change ChevalleyExceptionalModel S .E7 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordE7 (p^f) := chev_order h
    rw [ho,ordE7,groupOrder]
    congr 1
    ac_rfl
  | e8 =>
    change ChevalleyExceptionalModel S .E8 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordE8 (p^f) := chev_order h
    rw [ho,ordE8,groupOrder]
    ac_rfl
  | e6Twisted =>
    change ChevalleyExceptionalModel S .twistedE6 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordTwistedE6 (p^f) := chev_order h
    rw [ho,ordTwistedE6,groupOrder]
    congr 1
    ac_rfl
  | d4Twisted =>
    change ChevalleyExceptionalModel S .trialityD4 p f at h
    refine ⟨⟨h.1.1,h.1.2.1,by simp,by simp [ExceptionalFamily.specialBase]⟩,?_⟩
    have ho : Nat.card S = ordTrialityD4 (p^f) := chev_order h
    exact ho

#print axioms parameters

end HS.Classified
