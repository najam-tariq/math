import NT.GraphTheory.LoopyGames.Checkpoint
import NT.GraphTheory.LoopyGames.Input

namespace KNSV

abbrev WireRows := List (Nat×Nat)

def unpack (code : Nat) : State := unpackState 13 code

structure Route where
  src : Nat
  count : Nat
  dst : List Nat
  deriving Repr

def sources (rs : List Route) : WireRows := rs.map fun r => (r.src,r.count)

def deliveries (rs : List Route) : WireRows :=
  rs.flatMap fun r => r.dst.map fun code => (code,r.count)

/-- Check only a single row's one or two successors. A route is not
permitted to assign its own successors or change the input weight. -/
def localRoute (e : Edge) (es : List Edge) (r : Route) : Bool :=
  decide (advance e es (unpack r.src) = r.dst.map unpack)

def checkRoutes (e : Edge) (es : List Edge) (rs : List Route) : Bool :=
  rs.all (localRoute e es)

/-- The aggregation's keys are only numeric codes. Correctness follows
even if different codes decode to the same forest state. -/
def collectWire (xs : WireRows) : WireRows :=
  CounterTrie.rows (CounterTrie.addAll (fun c => c % 65521) 12 (.empty 12) xs)

theorem unpack_weight (w : State→Nat) (xs : WireRows) :
    weighted w (unpackRows xs) = weighted (fun c => w (unpack c)) xs := by
  simp [weighted,unpackRows,unpack,List.map_map,Function.comp_def]

private theorem packedWeight_append (w : Nat→Nat) (L R : WireRows) :
    weighted w (L++R)=weighted w L+weighted w R := by
  simp [weighted,List.map_append,List.sum_append]

theorem collectWire_correct (w : Nat→Nat) (xs : WireRows) :
    weighted w (collectWire xs)=weighted w xs := by
  unfold collectWire
  rw [CounterTrie.addAll_weighted]
  simp [weighted,CounterTrie.rows]

theorem routes_correct (e : Edge) (es : List Edge) (rs : List Route)
    (h : checkRoutes e es rs=true) (w : State→Nat) :
    weighted w (fastStep e es (unpackRows (sources rs))) =
      weighted (fun c => w (unpack c)) (deliveries rs) := by
  rw [fastStepWeight,unpack_weight]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [checkRoutes,List.all_cons,Bool.and_eq_true] at h
    have he : advance e es (unpack r.src)=r.dst.map unpack := of_decide_eq_true h.1
    simp only [sources,deliveries,List.map_cons,List.flatMap_cons,packedWeight_append]
    have h₁ : weighted (fun c => w (unpack c)) (r.dst.map (fun code => (code,r.count))) =
        r.count*((r.dst.map unpack).map w).sum := by
      simp only [weighted,List.map_map,Function.comp_def]
      rw [← List.sum_map_mul_left]
    have hh := ih h.2
    unfold sources deliveries at hh
    rw [h₁, ← hh]
    simp [weighted,he]

theorem wireStep_checked (e : Edge) (es : List Edge) (rs : List Route)
    (h : checkRoutes e es rs=true) (B : WireRows) (hB : collectWire (deliveries rs)=B)
    (w : State→Nat) :
    weighted w (fastStep e es (unpackRows (sources rs)))=weighted w (unpackRows B) := by
  rw [routes_correct _ _ _ h,unpack_weight,← hB,collectWire_correct]

#print axioms wireStep_checked

end KNSV
