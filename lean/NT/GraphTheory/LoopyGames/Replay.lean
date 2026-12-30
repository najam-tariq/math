import NT.GraphTheory.LoopyGames.Buckets
import NT.GraphTheory.LoopyGames.Prefix
import NT.GraphTheory.LoopyGames.Histogram

namespace KNSV

/-- Each numerical step converts its input weighted table into
the declared output weighted table, for every possible subsequent query. -/
def CheckedStep (e : Edge) (es : List Edge) (A B : Table) : Prop :=
  ∀ w : State→Nat, weighted w (fastStep e es A)=weighted w B

/-- Composable certificates for a suffix of the graph's edge scan. -/
inductive TableReplay : List Edge → Table → Table → Prop
  | nil (T : Table) : TableReplay [] T T
  | cons {A B C : Table} {e : Edge} {es : List Edge}
    (h : CheckedStep e es A B) (rest : TableReplay es B C) :
    TableReplay (e::es) A C

theorem TableReplay.correct {es : List Edge} {A B : Table} (h : TableReplay es A B)
    (w : State→Nat) (hf : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},List.Perm s t → w s=w t) :
    weighted w (fastRun es A)=weighted w B := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [fastRun]
    exact (fastRun_congr_weight hs _ w hf hp).trans ih

theorem TableReplay.count {K : Type*} [BEq K] {es : List Edge} {A B : Table}
    (h : TableReplay es A B) (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s)
    (hp : ∀ {s t},List.Perm s t → key s=key t) (k : K) :
    tableCount key k (fastRun es A)=tableCount key k B := by
  rw [as_weighted,as_weighted]
  apply h.correct
  · intro m s
    rw [hf]
  · intro s t hst
    rw [hp hst]

theorem countG_replayed {K : Type*} [BEq K] {B : Table}
    (h : TableReplay (graphG.drop 4) prefixG B) (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s)
    (hp : ∀ {s t},List.Perm s t → key s=key t) (k : K) :
    tableCount key k (fastTable 13 graphG)=tableCount key k B := by
  unfold fastTable
  rw [fastRun_prefix 4,prefixG_checked]
  exact h.count key hf hp k

theorem countH_replayed {K : Type*} [BEq K] {B : Table}
    (h : TableReplay (graphH.drop 4) prefixH B) (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s)
    (hp : ∀ {s t},List.Perm s t → key s=key t) (k : K) :
    tableCount key k (fastTable 13 graphH)=tableCount key k B := by
  unfold fastTable
  rw [fastRun_prefix 4,prefixH_checked]
  exact h.count key hf hp k

/-- A verified initial segment, retaining the original future vertex
masks all the way through its final transition. -/
inductive ReplayPrefix : Nat → List Edge → Table → Table → Prop
  | nil (es : List Edge) (T : Table) : ReplayPrefix 0 es T T
  | cons {k : Nat} {e : Edge} {es : List Edge} {A B C : Table}
    (h : CheckedStep e es A B) (rest : ReplayPrefix k es B C) :
    ReplayPrefix (k+1) (e::es) A C

theorem ReplayPrefix.correct {k : Nat} {es : List Edge} {A B : Table}
    (h : ReplayPrefix k es A B) (w : State→Nat)
    (hf : ∀ m s,w (forget m s)=w s)
    (hp : ∀ {s t},List.Perm s t → w s=w t) :
    weighted w (fastRun es A)=weighted w (fastRun (es.drop k) B) := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [fastRun,List.drop_succ_cons]
    exact (fastRun_congr_weight hs _ w hf hp).trans ih

theorem ReplayPrefix.count {K : Type*} [BEq K] {k : Nat} {es : List Edge} {A B : Table}
    (h : ReplayPrefix k es A B) (key : State→K)
    (hf : ∀ m s,key (forget m s)=key s)
    (hp : ∀ {s t},List.Perm s t → key s=key t) (q : K) :
    tableCount key q (fastRun es A)=tableCount key q (fastRun (es.drop k) B) := by
  rw [as_weighted,as_weighted]
  apply h.correct
  · intro m s
    rw [hf]
  · intro s t hst
    rw [hp hst]

#print axioms ReplayPrefix.correct
#print axioms TableReplay.correct

end KNSV
