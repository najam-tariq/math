import NT.Combinatorics.DickeyRosenberg.Fillings

namespace DickeyRosenberg
open Set
open scoped BigOperators

noncomputable section

def eventSlots (z : ℕ) : Set ℕ := Icc 1 z
abbrev History (T : Tree) (z : ℕ) := Filled T (z+1) (eventSlots z)

instance positionsFinite (T : Tree) : Finite T.positions := T.positions_finite.to_subtype

instance filledFinite (T : Tree) (cap : ℕ) (S : Set ℕ) : Finite (Filled T cap S) := by
  let g (f : Filled T cap S) (p : T.positions) : Fin cap :=
    ⟨f.val p.val, f.property.1.bound T.closed p.property⟩
  apply Finite.of_injective g
  intro f f' he
  apply Subtype.ext
  funext p
  by_cases h : p∈T.positions
  · exact congrArg Fin.val (congrFun he ⟨p,h⟩)
  · rw [f.property.1.zero _ h,f'.property.1.zero _ h]

theorem slots_eq_finite (z : ℕ) : Nat.card (eventSlots z) = z := by
  let f (j : Fin z) : eventSlots z := ⟨j.val+1,by
    have := j.isLt
    constructor <;> omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Fin.ext
      have he := congrArg Subtype.val h
      change x.val+1=y.val+1 at he
      omega
    · rintro ⟨j,hj⟩
      have hj0 : 1≤j := hj.1
      have hj1 : j≤z := hj.2
      refine ⟨⟨j-1,by omega⟩,?_⟩
      apply Subtype.ext
      change j-1+1=j
      omega
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]

def childrenWithRoot (A B : Tree) (x : Option (A.positions ⊕ B.positions)) :
    (Tree.fork A B).positions :=
  match x with
  | none => ⟨[],by simp⟩
  | some (.inl p) => ⟨p.val++[false],(Tree.mem_fork_false ..).2 p.property⟩
  | some (.inr p) => ⟨p.val++[true],(Tree.mem_fork_true ..).2 p.property⟩

theorem childrenWithRoot_bijective (A B : Tree) : Function.Bijective (childrenWithRoot A B) := by
  constructor
  · intro x y hh
    have H := congrArg Subtype.val hh
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        cases y <;> simp [childrenWithRoot] at H
    | some x =>
      cases y with
      | none => cases x <;> simp [childrenWithRoot] at H
      | some y =>
        cases x <;> cases y <;>
          have hr := congrArg List.reverse H <;>
          simp [childrenWithRoot,List.reverse_append] at hr
        · rename_i x y
          exact congrArg (fun p : A.positions => (some (Sum.inl p) : Option (A.positions ⊕ B.positions))) (Subtype.ext hr)
        · rename_i x y
          exact congrArg (fun p : B.positions => (some (Sum.inr p) : Option (A.positions ⊕ B.positions))) (Subtype.ext hr)
  · intro p
    obtain ⟨p, hp⟩ := p
    revert hp
    refine Tree.cases_position (P := fun p => ∀ hp : p∈(Tree.fork A B).positions,
      ∃ x, childrenWithRoot A B x=⟨p,hp⟩) ?_ ?_ ?_ p
    · intro hp; exact ⟨none,rfl⟩
    · intro p hp; exact ⟨some (.inl ⟨p,(Tree.mem_fork_false A B p).1 hp⟩),rfl⟩
    · intro p hp; exact ⟨some (.inr ⟨p,(Tree.mem_fork_true A B p).1 hp⟩),rfl⟩

theorem positions_count (T : Tree) : Nat.card T.positions=T.internal := by
  induction T with
  | leaf =>
    change Nat.card (↑(∅ : Set Position))=0
    exact Nat.card_of_isEmpty
  | fork A B ha hb =>
    rw [← Nat.card_congr (Equiv.ofBijective _ (childrenWithRoot_bijective A B)),
      Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _),
      Nat.card_sum,Nat.card_sum,ha,hb,Tree.internal]
    simp

def eventMap {T : Tree} {z : ℕ} (h : History T z) (p : T.positions) : eventSlots z :=
  ⟨h.val p.val, by
    have he := congrArg (fun S : Set ℕ => h.val p.val∈S) h.property.2
    exact he.mp ⟨p.val,p.property,rfl⟩⟩

theorem eventMap_onto {T : Tree} {z : ℕ} (h : History T z) :
    Function.Surjective (eventMap h) := by
  rintro ⟨j,hj⟩
  have hu := h.property.2.symm ▸ hj
  obtain ⟨p,hp,he⟩ := (show j∈used T.positions h.val from hu)
  exact ⟨⟨p,hp⟩,Subtype.ext he⟩

theorem count_bound {T : Tree} {z : ℕ} (h : History T z) : z≤T.internal := by
  have hh := Nat.card_le_card_of_surjective _ (eventMap_onto h)
  rw [slots_eq_finite,positions_count] at hh
  exact hh

theorem last_slot_no_ties {T : Tree} (h : History T T.internal) :
    Function.Bijective (eventMap h) := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨eventMap_onto h,?_⟩
  rw [slots_eq_finite,positions_count]

inductive Descendant : Position → Position → Prop
  | child (b : Bool) (p : Position) : Descendant (b::p) p
  | further {a b c : Position} : Descendant a b → Descendant b c → Descendant a c

theorem strict_ancestors {T : Tree} {z : ℕ} (h : History T z)
    {child parent : Position} (hd : Descendant child parent) (hc : child∈T.positions) :
    parent∈T.positions ∧ h.val child < h.val parent := by
  induction hd with
  | child b p => exact ⟨T.closed hc,h.property.1.edge b p hc⟩
  | further _ _ ih₁ ih₂ =>
    obtain ⟨hb,h₁⟩ := ih₁ hc
    obtain ⟨hp,h₂⟩ := ih₂ hb
    exact ⟨hp,h₁.trans h₂⟩

def historyCount (T : Tree) (z : ℕ) : ℕ := Nat.card (History T z)

theorem historyCount_zero {T : Tree} {z : ℕ} (hz : T.internal<z) : historyCount T z=0 := by
  letI : IsEmpty (History T z) := ⟨fun h => (not_le_of_gt hz) (count_bound h)⟩
  exact Nat.card_of_isEmpty

theorem historyCount_le {A B : Tree} (h : A ≼ₕ B) (z : ℕ) :
    historyCount A z≤historyCount B z := by
  obtain ⟨f⟩ := h (z+1) (eventSlots z)
  exact Nat.card_le_card_of_injective f f.injective

def total (T : Tree) (n : ℕ) : ℕ := ∑ z ∈ Finset.range n, historyCount T z

theorem total_le {A B : Tree} (h : A ≼ₕ B) (n : ℕ) : total A n≤total B n :=
  Finset.sum_le_sum (fun z _ => historyCount_le h z)

theorem total_strict {A B : Tree} (h : A ≼ₕ B) {z n : ℕ} (hz : z<n)
    (hZ : historyCount A z<historyCount B z) : total A n<total B n := by
  exact Finset.sum_lt_sum (fun k _ => historyCount_le h k) ⟨z,Finset.mem_range.2 hz,hZ⟩

end
end DickeyRosenberg
