import NT.GraphTheory.LoopyGames.Trie

namespace KNSV

def unpackState : Nat → Nat → State
  | 0, _ => []
  | fuel+1, x =>
    if x=0 then [] else
      let b := x % 4194304
      ⟨b/512,b/32%16,b%32⟩ :: unpackState fuel (x/4194304)

def unpackRows (xs : List (Nat×Nat)) : Table :=
  xs.map (fun (x,n) => (unpackState 13 x,n))

/-- Replay a prefix but retain the actual future masks from the full
ordered edge list. The checked prefix can then replace that part of the run. -/
def fastPrefix : Nat → List Edge → Table → Table
  | 0, _, T => T
  | _+1, [], T => T
  | k+1, e::es, T => fastPrefix k es (fastStep e es T)

theorem fastRun_prefix (k : Nat) (es : List Edge) (T : Table) :
    fastRun es T=fastRun (es.drop k) (fastPrefix k es T) := by
  induction k generalizing es T with
  | zero => rfl
  | succ k ih =>
    cases es with
    | nil => rfl
    | cons e es => exact ih es (fastStep e es T)

private theorem weighted_append (w : State→Nat) (A B : Table) :
    weighted w (A++B)=weighted w A+weighted w B := by
  simp [weighted,List.sum_append]

/-- A step can be verified on independent input chunks. The choice of
chunk boundaries has no effect on any weighted sum of the output. -/
theorem chunk_step_weight (e : Edge) (es : List Edge) (chunks : List Table) (w : State→Nat) :
    weighted w (fastStep e es chunks.flatten)=
      weighted w (chunks.flatMap (fastStep e es)) := by
  induction chunks with
  | nil => simp [fastStep,CounterTrie.addAll,CounterTrie.rows,weighted]
  | cons C Cs ih =>
    simp only [List.flatten_cons,List.flatMap_cons]
    rw [weighted_append,fastStepWeight,weighted_append,← fastStepWeight w e es C,
      ← fastStepWeight w e es Cs.flatten,ih]

theorem chunk_checkpoint (e : Edge) (es : List Edge) (chunks : List (Table×Table))
    (h : ∀ C∈chunks, fastStep e es C.1=C.2) (w : State→Nat) :
    weighted w (fastStep e es (chunks.map Prod.fst).flatten)=
      weighted w (chunks.map Prod.snd).flatten := by
  rw [chunk_step_weight]
  congr 1
  induction chunks with
  | nil => rfl
  | cons C Cs ih =>
    have he := h C List.mem_cons_self
    have ht : ∀ D∈Cs, fastStep e es D.1=D.2 := fun _ hm => h _ (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,he,ih ht]

/-- Replacing a checkpoint with an equal weighted distribution
preserves the arithmetic output of all remaining edge steps. -/
theorem fastRun_congr_weight {A B : Table} (h : ∀ w : State→Nat,weighted w A=weighted w B)
    (es : List Edge) (w : State→Nat) (hf : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},List.Perm s t → w s=w t) :
    weighted w (fastRun es A)=weighted w (fastRun es B) := by
  rw [fastEval w hf hp,fastEval w hf hp]
  exact h _

#print axioms chunk_checkpoint
#print axioms fastRun_congr_weight

end KNSV
