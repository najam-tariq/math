import NT.GraphTheory.LoopyGames.Replay
import NT.GraphTheory.LoopyGames.KeyCalc

namespace KNSV

open Finset
open scoped BigOperators

/-- The packed number represents a U-monomial index. No injectivity
assumption on encodings is needed: every stored index is checked after
decoding it back to its actual coefficient key. -/
def unpackSizes : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, a => if a=0 then [] else a%16 :: unpackSizes n (a/16)

def unpackIndex (code : Nat) : UIndex :=
  (unpackSizes 13 (code/32),code%32)

def decodedProjection (xs : WireRows) : List (UIndex×Nat) :=
  xs.map fun (c,n) => (unpackIndex c,n)

abbrev UPacket := WireRows×List WireRows

def tidyWire (xs : WireRows) : WireRows :=
  (collectWire xs).insertionSort (fun a b => a.1≤b.1)

private theorem tidyWire_weight (w : Nat→Nat) (xs : WireRows) :
    weighted w (tidyWire xs)=weighted w xs := by
  unfold tidyWire
  have h := (List.perm_insertionSort (fun a b : Nat×Nat => a.1≤b.1) (collectWire xs)).map
    (fun (c,n) => n*w c)
  change (List.map (fun (c,n) => n*w c)
    (List.insertionSort _ (collectWire xs))).sum = _
  rw [h.sum_eq]
  exact collectWire_correct w xs

private theorem wireWeight_append (w : Nat→Nat) (A B : WireRows) :
    weighted w (A++B)=weighted w A+weighted w B := by
  simp [weighted,List.sum_append]

private theorem sum_gathered (p : Nat) (hp : 0<p) (xs : List UPacket)
    (h : ∀ C∈xs, shardWith shardHash p C.1=C.2) (w : Nat→Nat) :
    (∑ i : Fin p, weighted w (gather (xs.map Prod.snd) i.1)) =
      weighted w (xs.flatMap Prod.fst) := by
  induction xs with
  | nil => simp [gather,weighted]
  | cons C Cs ih =>
    have hh := h C List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold gather
    simp only [List.map_cons,List.flatMap_cons]
    simp_rw [wireWeight_append,←hh,wireAt_shard]
    rw [Finset.sum_add_distrib,bucket_sum shardHash p hp]
    change weighted w C.1 + (∑ i : Fin p, weighted w (gather (Cs.map Prod.snd) i.1)) =
      weighted w C.1+weighted w (Cs.flatMap Prod.fst)
    rw [ht]

private theorem decodedProjection_weight (w : UIndex→Nat) (xs : WireRows) :
    weighted w (decodedProjection xs) = weighted (fun c => w (unpackIndex c)) xs := by
  simp [decodedProjection,weighted,List.map_map,Function.comp_def]

private theorem project_weight (T : Table) (k : UIndex) :
    weighted (fun q => if q==k then 1 else 0) (uProject T) = tableCount uKey k T := by
  rw [as_weighted]
  simp [uProject,weighted,uKeyCalc_eq,List.map_map,Function.comp_def]

/-- Terminal comparison in small buckets of packed U-monomial indices.
The buckets and the tabulation code need not be injective. -/
theorem uEq_of_numericPackets {A B : Table} (p : Nat) (hp : 0<p)
    (packA packB : List UPacket)
    (hA : uProject A=decodedProjection (packA.flatMap Prod.fst))
    (hB : uProject B=decodedProjection (packB.flatMap Prod.fst))
    (shA : ∀ C∈packA, shardWith shardHash p C.1=C.2)
    (shB : ∀ C∈packB, shardWith shardHash p C.1=C.2)
    (hm : ∀ i : Fin p, tidyWire (gather (packA.map Prod.snd) i.1) =
                               tidyWire (gather (packB.map Prod.snd) i.1))
    (k : UIndex) : tableCount uKey k A=tableCount uKey k B := by
  rw [←project_weight A k,←project_weight B k,hA,hB,decodedProjection_weight,decodedProjection_weight]
  rw [←sum_gathered p hp packA shA,←sum_gathered p hp packB shB]
  apply Finset.sum_congr rfl
  intro i _
  rw [←tidyWire_weight (fun c => if unpackIndex c==k then 1 else 0) (gather (packA.map Prod.snd) i.1),
      ←tidyWire_weight (fun c => if unpackIndex c==k then 1 else 0) (gather (packB.map Prod.snd) i.1),hm i]

#print axioms uEq_of_numericPackets

end KNSV
