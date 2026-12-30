import NT.GraphTheory.LoopyGames.Histogram

namespace KNSV

/-- A structurally recursive sort for kernel evaluation of the keys.
The polynomial definitions are unchanged. -/
def rankSort (xs : List Nat) : List Nat :=
  xs.insertionSort (· ≤ ·)

private theorem rankSort_eq (xs : List Nat) : rankSort xs=xs.mergeSort := by
  unfold rankSort
  letI : Std.Antisymm (fun a b : Nat => a ≤ b) := ⟨fun _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂⟩
  exact (List.mergeSort_eq_insertionSort (fun a b : Nat => a≤b) xs).symm

def uKeyCalc (s : State) : UIndex :=
  (rankSort (s.map Block.size),(s.map Block.activity).sum)

def loopyKeyCalc (s : State) : List Nat :=
  rankSort (s.map fun b => b.size-1+b.activity)

theorem uKeyCalc_eq : uKeyCalc=uKey := by
  funext s
  simp only [uKeyCalc,uKey,rankSort_eq]

theorem loopyKeyCalc_eq : loopyKeyCalc=loopyKey := by
  funext s
  simp only [loopyKeyCalc,loopyKey,rankSort_eq]

def uProject (T : Table) : List (UIndex×Nat) := T.map fun r => (uKeyCalc r.1,r.2)

def keyBucket (p : Nat) (k : UIndex) : Nat := keyHash k % p

def histFromProjected (p i : Nat) (rows : List (UIndex×Nat)) : List (UIndex×Nat) :=
  let xs := rows.filter fun r => keyBucket p r.1 == i
  let ys := CounterTrie.rows (CounterTrie.addAll keyHash 10 (.empty 10) xs)
  ys.insertionSort (fun a b => uLess a.1 b.1=true)

private theorem countFilter (p : Nat) (k : UIndex) (xs : List (UIndex × Nat)) :
    weighted (fun t => if t==k then 1 else 0) (xs.filter (fun r => keyBucket p r.1 == keyBucket p k)) =
      weighted (fun t => if t==k then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t,c⟩ := x
    by_cases h : t=k
    · subst t
      simpa [List.filter_cons,weighted] using congrArg (fun n => c+n) ih
    · by_cases hb : keyBucket p t = keyBucket p k <;>
        simpa [List.filter_cons,weighted,beq_iff_eq,hb,h] using ih

theorem projectedBucket_count (p : Nat) (k : UIndex) (xs : List (UIndex×Nat)) :
    weighted (fun q => if q==k then 1 else 0)
      (histFromProjected p (keyBucket p k) xs)=
      weighted (fun q => if q==k then 1 else 0) xs := by
  unfold histFromProjected
  let ys := CounterTrie.rows (CounterTrie.addAll keyHash 10 (.empty 10)
    (xs.filter (fun r => keyBucket p r.1 == keyBucket p k)))
  let f : UIndex×Nat → Nat := fun r => r.2*(if r.1==k then 1 else 0)
  change ((List.insertionSort _ ys).map f).sum = _
  rw [((List.perm_insertionSort _ _ : (List.insertionSort (fun a b : UIndex×Nat => uLess a.1 b.1=true) ys).Perm ys).map f).sum_eq]
  change weighted (fun q => if q==k then 1 else 0) ys = _
  dsimp only [ys]
  rw [CounterTrie.addAll_weighted,countFilter]
  simp [CounterTrie.rows,weighted]

theorem uEq_of_projectBuckets {A B : Table} (p : Nat) (hp : 0<p)
    (h : ∀ i : Fin p, histFromProjected p i.1 (uProject A) = histFromProjected p i.1 (uProject B))
    (k : UIndex) : tableCount uKey k A=tableCount uKey k B := by
  have he (T : Table) : weighted (fun q => if q==k then 1 else 0) (uProject T)=tableCount uKey k T := by
    rw [as_weighted]
    simp [uProject,weighted,uKeyCalc_eq,List.map_map,Function.comp_def]
  rw [← he A,← he B,← projectedBucket_count p k (uProject A),← projectedBucket_count p k (uProject B)]
  rw [h (⟨keyBucket p k,Nat.mod_lt _ hp⟩ : Fin p)]

#print axioms uEq_of_projectBuckets

end KNSV
