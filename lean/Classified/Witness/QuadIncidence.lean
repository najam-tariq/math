module

public import Witness.QuadFamily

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


def EdgeTravel (Q : QuadraticForm K E) :=
  ∀ a b : Edges Q, ∃ g : Omega Q,
    g.val.val a.val.1.val=b.val.1.val ∧ g.val.val a.val.2=b.val.2

def onSingular (g : Omega Q) : Singular Q ≃ Singular Q :=
  g.val.val.toEquiv.subtypeEquiv (fun x => by
    change Q x=0 ∧ x≠0 ↔ Q (g.val.val x)=0 ∧ g.val.val x≠0
    rw [g.val.property,g.val.val.map_ne_zero_iff])

theorem flat_count [Finite E] (ht : TransNull Q) (hp : EdgeTravel Q)
    (e : Singular Q) (F : MulAut (project (orth Q)))
    (W : Submodule K E) (hw : ∀ x∈W, Q x=0) (hc : Compatible Q F e.val W) :
    Nat.card (Edges Q) ∣ Nat.card (Singular Q)*((Nat.card W-1)*(Nat.card W-Nat.card K)) := by
  obtain ⟨B,hB,hQ,hs⟩ := flat_family Q ht e F W hw hc
  let R (x : Singular Q) (a : Edges Q) := a.val.1.val∈B x ∧ a.val.2∈B x
  apply BinarySp.incidence R
  · intro x
    change Nat.card (FlatPair Q (B x))=_
    rw [←Nat.card_congr (pairEquivalence Q _ (hQ x)),raw_count,hB]
  intro a b
  obtain ⟨k,hk,hl⟩ := hp a b
  obtain ⟨g,hg⟩ := (F.surjective.comp (show Function.Surjective (bar Q) from
    QuotientGroup.mk'_surjective _)) (bar Q k)
  apply Nat.card_congr
  apply (onSingular Q g).subtypeEquiv
  intro x
  have hh := hs g k hg x (onSingular Q g x) rfl
  unfold R
  rw [hh,hh a.val.2,hk,hl]

theorem plane_incidence [Finite K] [Finite E] (h : TwoPairs Q) (hr : Regular Q)
    (ht : TransNull Q) (hs : Nonempty (Singular Q))
    (F : MulAut (project (orth (plane Q)))) (W : Submodule K (PlaneSpace K E))
    (hw : ∀ x∈W, plane Q x=0) (hc : Compatible (plane Q) F (left K E) W) :
    Nat.card K * Nat.card (Singular Q) ∣ (Nat.card W-1)*(Nat.card W-Nat.card K) := by
  let e : Singular (plane Q) := ⟨left K E,left_zero _,fun he =>
    one_ne_zero (α:=K) (congrArg Prod.fst he)⟩
  letI : Nonempty (Singular (plane Q)) := ⟨e⟩
  have he := flat_count _ (plane_trans Q hr hs)
    (fun a b => adj_travel Q h hr ht hs _ _ a.property b.property) e F W hw hc
  rwa [pair_count Q hr,Nat.mul_dvd_mul_iff_left Nat.card_pos] at he

#print axioms plane_incidence

end
end HS.AlmostSimple.Quadratic
