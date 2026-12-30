module

public import Witness.EvenTrace

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v u : V} {α : Type} [MulAction (sp B) α] {c : K}

abbrev Reached (a : Moving B v c α) (u : V) := Set.range (traceBlock B a u)

def base (a : Moving B v c α) (u : V) : Reached B a u :=
  ⟨traceBlock B a u 0,0,rfl⟩

variable [Finite K] [Finite V] [CharP K 2]

theorem reached_count [Finite α] (a : Moving B v c α) (h : B.pair v u=1)
    (hs : Shifts B a.val v u) (hq : 4≤Nat.card K) :
    Nat.card (perp B v u)+2 ≤ 3*Nat.card (Reached B a u) := by
  classical
  let W := perp B v u
  let T := fun x : BinarySp.NZ W => Flat B a.val v u x.val
  let G := {x : BinarySp.NZ W // ¬T x}
  let R := {z : Reached B a u // z≠base B a u}
  have ne (x : G) : traceBlock B a u x.val.val≠traceBlock B a u 0 := by
    intro he
    apply x.property
    apply bad_flat B h hs x.val.property
    obtain ⟨t,ht⟩ := (trace_hit B a _ _).mp he
    have h0 : tr B (0:W).val 1=1 := sp_ext B fun z => by simp [tr_apply]
    exact ⟨t,by rwa [h0,one_smul] at ht⟩
  let g : G → R := fun x =>
    ⟨⟨traceBlock B a u x.val.val,x.val.val,rfl⟩,fun he => ne x (congrArg Subtype.val he)⟩
  have hb : Nat.card G ≤ Nat.card R*2 := by
    apply fiber_two g
    intro x y z hy hz hy' hz'
    have h1 := (trace_hit B a x.val.val y.val.val).mp (congrArg (fun i : R => i.val.val) hy)
    have h2 := (trace_hit B a x.val.val z.val.val).mp (congrArg (fun i : R => i.val.val) hz)
    exact Subtype.ext (Subtype.ext (hit_unique B a h hs x.val.property x.property h1 h2
      (fun e => hy' (Subtype.ext (Subtype.ext e))) (fun e => hz' (Subtype.ext (Subtype.ext e)))))
  have hr : Nat.card R=Nat.card (Reached B a u)-1 := by
    let b := base B a u
    change Nat.card ↥({x : Reached B a u | x≠b})=_
    rw [show {x : Reached B a u | x≠b}=(Set.univ : Set (Reached B a u)) \ {b} by ext; simp,
      Nat.card_coe_set_eq, Set.ncard_diff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]
  have he : Nat.card {x // T x}+Nat.card G=Nat.card W-1 :=
    (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl T))).trans (BinarySp.nz_card W)
  have hf : 3*Nat.card {x // T x} ≤ Nat.card W-1 := flat_count B a u hq
  have hw := Nat.card_pos (α:=W)
  haveI : Nonempty (Reached B a u) := ⟨base B a u⟩
  have ht := Nat.card_pos (α:=Reached B a u)
  change Nat.card W+2 ≤ _
  omega

#print axioms reached_count

end
end HS.AlmostSimple.Polar
