import NT.GraphTheory.LoopyGames.Compression

namespace KNSV

/-- Hashes only route an insertion. Collisions are checked with equality
inside a bucket, so neither the hash nor the bucket order is trusted. -/
inductive CounterTrie (K : Type) : Nat → Type
  | empty (d : Nat) : CounterTrie K d
  | bucket (rows : List (K × Nat)) : CounterTrie K 0
  | fork {d : Nat} (l r : CounterTrie K d) : CounterTrie K (d+1)

namespace CounterTrie

def addRow {K : Type} [DecidableEq K] (k : K) (n : Nat) :
    List (K×Nat) → List (K×Nat)
  | [] => [(k,n)]
  | (q,m)::xs => if k=q then (q,m+n)::xs else (q,m)::addRow k n xs

def rows {K : Type} {d : Nat} : CounterTrie K d → List (K×Nat)
  | .empty _ => []
  | .bucket xs => xs
  | .fork l r => rows l ++ rows r

def put {K : Type} [DecidableEq K] (k : K) (n hash : Nat) :
    (d : Nat) → CounterTrie K d → CounterTrie K d
  | 0, .empty _ => .bucket [(k,n)]
  | 0, .bucket xs => .bucket (addRow k n xs)
  | d+1, .empty _ => if hash.testBit d
      then .fork (.empty d) (put k n hash d (.empty d))
      else .fork (put k n hash d (.empty d)) (.empty d)
  | d+1, .fork l r => if hash.testBit d
      then .fork l (put k n hash d r)
      else .fork (put k n hash d l) r

private theorem addRow_weighted {K : Type} [DecidableEq K] (w : K → Nat) (k : K) (n : Nat)
    (L : List (K×Nat)) : weighted w (addRow k n L)=weighted w L+n*w k := by
  induction L with
  | nil => simp [addRow,weighted]
  | cons q qs ih =>
    obtain ⟨q,m⟩ := q
    by_cases h : k=q
    · subst q
      simp only [addRow,if_true,weighted,List.map_cons,List.sum_cons,add_mul]
      omega
    · simp only [addRow,if_neg h,weighted,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      omega

private theorem weighted_append {K : Type} (w : K → Nat) (a b : List (K×Nat)) :
    weighted w (a++b)=weighted w a+weighted w b := by simp [weighted,List.sum_append]

theorem put_weighted {K : Type} [DecidableEq K] (w : K→Nat) (k : K) (n hash d : Nat)
    (T : CounterTrie K d) : weighted w (rows (put k n hash d T))=weighted w (rows T)+n*w k := by
  induction d with
  | zero =>
    cases T
    · simp [put,rows,weighted]
    · exact addRow_weighted w k n _
  | succ d ih =>
    cases T with
    | empty _ =>
      have he : weighted w (rows (put k n hash d (.empty d)))=n*w k := by
        simpa [rows,weighted] using ih (.empty d)
      by_cases h : hash.testBit d=true
      · rw [put,if_pos h]
        change weighted w ([] ++ rows (put k n hash d (.empty d)))=weighted w []+n*w k
        rw [weighted_append,he]
      · rw [put,if_neg h]
        change weighted w (rows (put k n hash d (.empty d)) ++ [])=weighted w []+n*w k
        rw [List.append_nil,he]
        simp [weighted]
    | fork l r =>
      by_cases h : hash.testBit d <;>
        simp [put,rows,h,weighted_append,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

def addAll {K : Type} [DecidableEq K] (hash : K→Nat) (d : Nat) :
    CounterTrie K d → List (K×Nat) → CounterTrie K d
  | T, [] => T
  | T, (k,n)::xs => addAll hash d (put k n (hash k) d T) xs

theorem addAll_weighted {K : Type} [DecidableEq K] (w : K→Nat) (hash : K→Nat)
    (d : Nat) (L : List (K×Nat)) (T : CounterTrie K d) :
    weighted w (rows (addAll hash d T L))=weighted w (rows T)+weighted w L := by
  induction L generalizing T with
  | nil => simp [addAll,weighted]
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    rw [addAll,ih,put_weighted,Nat.add_assoc]
    rfl

end CounterTrie

def stateHash (s : State) : Nat :=
  s.foldl (fun h b => (1639*h+137*b.vertices+73*b.size+61*b.activity) % 65521) 1

def fastStep (e : Edge) (es : List Edge) (rows : Table) : Table :=
  CounterTrie.rows (CounterTrie.addAll stateHash 12 (.empty 12)
    (rows.flatMap fun (s,n) => (advance e es s).map (fun t => (t,n))))

def fastRun (es : List Edge) (rows : Table) : Table :=
  match es with
  | [] => rows
  | e::es => fastRun es (fastStep e es rows)

def fastTable (n : Nat) (es : List Edge) : Table :=
  fastRun es [(canonical (forget (liveMask es) (initial n)),1)]

theorem fastStepWeight (w : State → Nat) (e : Edge) (es : List Edge) (T : Table) :
    weighted w (fastStep e es T)=
      weighted (fun s => ((advance e es s).map w).sum) T := by
  unfold fastStep
  rw [CounterTrie.addAll_weighted]
  simp only [CounterTrie.rows,weighted,List.map_nil,List.sum_nil,zero_add]
  induction T with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,n⟩ := x
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    congr 1
    simp only [List.map_map,Function.comp_def]
    rw [← List.sum_map_mul_left]

theorem fastEval (w : State → Nat) (hf : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},List.Perm s t → w s=w t) (es : List Edge) (T : Table) :
    weighted w (fastRun es T)=weighted (fun s => weight w s es) T := by
  induction es generalizing T with
  | nil => simp [fastRun,weight,exhaustive]
  | cons e es ih =>
    rw [fastRun,ih,fastStepWeight]
    simpa only [weight_advance w hf hp]

theorem fastTable_correct {K : Type} [BEq K] (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s) (hp : ∀ {s t},List.Perm s t → key s=key t)
    (k : K) (n : Nat) (es : List Edge) :
    tableCount key k (fastTable n es)=
      ((exhaustive es (initial n)).filter (fun s => key s==k)).length := by
  let w : State→Nat := fun s => if key s==k then 1 else 0
  have hfw : ∀ m s,w (forget m s)=w s := fun m s => by simp [w,hf]
  have hpw : ∀ {s t},List.Perm s t → w s=w t := fun {_ _} h => by simp [w,hp h]
  rw [as_weighted]
  change weighted w (fastTable n es)=_
  unfold fastTable
  rw [fastEval w hfw hpw]
  simp only [weighted,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero]
  have hsort : (canonical (forget (liveMask es) (initial n))).Perm (forget (liveMask es) (initial n)) :=
    List.perm_insertionSort _ _
  rw [weight_perm w hpw es hsort,weight_forget w hfw es (fun _ => liveMask_has)]
  exact (length_as_sum key k _).symm

#print axioms fastTable_correct

end KNSV
