import NT.GraphTheory.LoopyGames.Trie

namespace KNSV

abbrev UIndex := List Nat×Nat

def undecoratedRows (T : Table) : List (UIndex×Nat) :=
  T.map fun x => (uKey x.1,x.2)

def keyHash (k : UIndex) : Nat :=
  k.1.foldl (fun h i => (257*h+i) % 65521) (k.2+13)

def sizesLex : List Nat → List Nat → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::as, b::bs => a<b || (a==b && sizesLex as bs)

def uLess (a b : UIndex) : Bool :=
  sizesLex a.1 b.1 || (a.1==b.1 && a.2≤b.2)

def uHistogram (T : Table) : List (UIndex×Nat) :=
  let rows := CounterTrie.rows (CounterTrie.addAll keyHash 10 (.empty 10) (undecoratedRows T))
  rows.insertionSort (fun a b => uLess a.1 b.1=true)

private theorem undecorated_weight (T : Table) (w : UIndex→Nat) :
    weighted w (undecoratedRows T)=weighted (fun s => w (uKey s)) T := by
  simp only [weighted,undecoratedRows,List.map_map,Function.comp_def]

theorem uHistogram_weight (T : Table) (w : UIndex→Nat) :
    weighted w (uHistogram T)=weighted (fun s => w (uKey s)) T := by
  unfold uHistogram
  rw [show weighted w
      (List.insertionSort _ (CounterTrie.rows
        (CounterTrie.addAll keyHash 10 (.empty 10) (undecoratedRows T))))=
      weighted w (CounterTrie.rows
        (CounterTrie.addAll keyHash 10 (.empty 10) (undecoratedRows T))) by
        unfold weighted
        exact ((List.perm_insertionSort _ _).map _).sum_eq]
  rw [CounterTrie.addAll_weighted,undecorated_weight]
  simp [CounterTrie.rows,weighted]

theorem uHistogram_congr {A B : Table} (h : uHistogram A=uHistogram B) (k : UIndex) :
    tableCount uKey k A=tableCount uKey k B := by
  rw [as_weighted,as_weighted]
  rw [← uHistogram_weight A (fun t => if t==k then 1 else 0),
    ← uHistogram_weight B (fun t => if t==k then 1 else 0),h]

private theorem sort_perm_eq {xs ys : List Nat} (h : xs.Perm ys) :
    xs.mergeSort=ys.mergeSort := by
  have hp : (xs.mergeSort).Perm (ys.mergeSort) :=
    (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)
  letI : Std.Antisymm (fun a b : Nat => a≤b) := ⟨fun _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂⟩
  apply List.Perm.eq_of_pairwise' (r:=fun a b : Nat => a≤b) _ _ hp
  · exact List.pairwise_mergeSort' _ _
  · exact List.pairwise_mergeSort' _ _

theorem uKey_perm {s t : State} (h : s.Perm t) : uKey s=uKey t := by
  unfold uKey
  rw [sort_perm_eq (h.map Block.size),(h.map Block.activity).sum_eq]

theorem loopyKey_perm {s t : State} (h : s.Perm t) : loopyKey s=loopyKey t :=
  sort_perm_eq (h.map _)

theorem uKey_forget (m : Nat) (s : State) : uKey (forget m s)=uKey s := by
  simp [uKey,forget,List.map_map,Function.comp_def]

theorem loopyKey_forget (m : Nat) (s : State) : loopyKey (forget m s)=loopyKey s := by
  simp [loopyKey,forget,List.map_map,Function.comp_def]

theorem uCoeff_fast (n : Nat) (es : List Edge) (k : UIndex) :
    uCoeff n es k=tableCount uKey k (fastTable n es) :=
  (fastTable_correct uKey uKey_forget uKey_perm k n es).symm

theorem loopyCoeff_fast (n : Nat) (es : List Edge) (k : List Nat) :
    normalizedLoopyCoeff n es k=tableCount loopyKey k (fastTable n es) :=
  (fastTable_correct loopyKey loopyKey_forget loopyKey_perm k n es).symm

#print axioms uCoeff_fast
#print axioms loopyCoeff_fast

end KNSV
