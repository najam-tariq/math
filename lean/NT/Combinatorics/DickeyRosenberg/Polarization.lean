import Mathlib

namespace DickeyRosenberg

abbrev Position := List Bool

def Closed (A : Set Position) : Prop :=
  ∀ {b : Bool} {p : Position}, b::p ∈ A → p ∈ A

/-- Positions are reversed words: adding a bit at the head goes down an edge. Zero
is reserved for positions that are absent, and is never an event slot. -/
structure Filling (A : Set Position) (cap : ℕ) (f : Position → ℕ) : Prop where
  zero : ∀ p, p∉A → f p = 0
  pos : ∀ p, p∈A → 0<f p
  root : []∈A → f []<cap
  edge : ∀ b p, b::p ∈ A → f (b::p) < f p

structure Pair where
  left : Position → ℕ
  right : Position → ℕ

namespace Pair

def low (f : Pair) (p : Position) := min (f.left p) (f.right p)
def high (f : Pair) (p : Position) := max (f.left p) (f.right p)

/-- The smaller and larger slot at a common position are orientation-free. -/
def Link (A B : Set Position) (f : Pair) (x y : Position) : Prop :=
  x∈A ∩ B ∧ y∈A ∩ B ∧ (∃ bit : Bool, y=bit::x) ∧ f.low x ≤ f.high y

/-- A singly present right child needs the higher of its two common parent slots.
Its numerical slot is recorded without an orientation. -/
def Force (A B : Set Position) (f : Pair) (p : Position) : Prop :=
  p∈A ∩ B ∧ ∃ bit : Bool, bit::p ∉ A ∧ bit::p ∈ B ∧ f.low p ≤ f.right (bit::p)

def Flip (A B : Set Position) (f : Pair) (p : Position) : Prop :=
  ∃ q, f.Force A B q ∧ Relation.EqvGen (f.Link A B) p q

theorem flip_link {A B : Set Position} {f : Pair} {p q : Position}
    (h : f.Link A B p q) : f.Flip A B p ↔ f.Flip A B q := by
  constructor
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,hk,.trans _ _ _ (.symm _ _ (.rel _ _ h)) hr⟩
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,hk,.trans _ _ _ (.rel _ _ h) hr⟩

theorem link_highRight {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) {p q : Position}
    (h : f.Link A B p q) : f.left p < f.right p ↔ f.left q < f.right q := by
  rcases h with ⟨hp,hq,⟨bit,rfl⟩,hle⟩
  have h₁ := hL.edge bit p hq.1
  have h₂ := hR.edge bit p hq.2
  unfold low high at hle
  omega

theorem force_highRight {A B : Set Position} {v : ℕ} {f : Pair}
    (hR : Filling B v f.right) {p : Position}
    (h : f.Force A B p) : f.left p < f.right p := by
  obtain ⟨_,bit,_,hB,hle⟩ := h
  have h := hR.edge bit p hB
  unfold low at hle
  omega

theorem linked_highRight {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) {p q : Position}
    (h : Relation.EqvGen (f.Link A B) p q) : f.left p < f.right p ↔ f.left q < f.right q := by
  induction h with
  | rel x y h => exact link_highRight hL hR h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem flip_highRight {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) {p : Position}
    (h : f.Flip A B p) : f.left p < f.right p := by
  obtain ⟨q,hq,hC⟩ := h
  exact (linked_highRight hL hR hC).mpr (force_highRight hR hq)

noncomputable def polarize (A B : Set Position) (f : Pair) : Pair := by
  classical
  exact ⟨fun p => if p∈A then (if p∈B ∧ f.Flip A B p then f.right p else f.left p)
      else f.right p,
    fun p => if p∈A ∧ p∈B then (if f.Flip A B p then f.left p else f.right p) else 0⟩

theorem left_both {A B : Set Position} {f : Pair} {p : Position} (hA : p∈A) (hB : p∈B)
    (h : f.Flip A B p) : (f.polarize A B).left p=f.right p := by simp [polarize,hA,hB,h]
theorem right_both {A B : Set Position} {f : Pair} {p : Position} (hA : p∈A) (hB : p∈B)
    (h : f.Flip A B p) : (f.polarize A B).right p=f.left p := by simp [polarize,hA,hB,h]
theorem left_same {A B : Set Position} {f : Pair} {p : Position} (hA : p∈A)
    (h : ¬(p∈B ∧ f.Flip A B p)) : (f.polarize A B).left p=f.left p := by simp [polarize,hA,h]
theorem right_same {A B : Set Position} {f : Pair} {p : Position} (hA : p∈A) (hB : p∈B)
    (h : ¬f.Flip A B p) : (f.polarize A B).right p=f.right p := by simp [polarize,hA,hB,h]
theorem left_of_not_mem {A B : Set Position} {f : Pair} {p : Position} (hA : p∉A) :
    (f.polarize A B).left p=f.right p := by simp [polarize,hA]
theorem right_of_not_both {A B : Set Position} {f : Pair} {p : Position} (hp : p∉A ∩ B) :
    (f.polarize A B).right p=0 := by
  have hh : ¬(p∈A ∧ p∈B) := hp
  simp [polarize,hh]

theorem left_mem_values {A B : Set Position} (f : Pair) (p : Position) :
    (f.polarize A B).left p=f.left p ∨ (f.polarize A B).left p=f.right p := by
  classical
  by_cases ha : p∈A
  · by_cases h : p∈B ∧ f.Flip A B p <;> simp [polarize,ha,h]
  · simp [polarize,ha]

theorem right_mem_values {A B : Set Position} (f : Pair) {p : Position} (hp : p∈A ∩ B) :
    (f.polarize A B).right p=f.left p ∨ (f.polarize A B).right p=f.right p := by
  classical
  have h : p∈A ∧ p∈B := hp
  simp only [polarize,if_pos h]
  split <;> simp

theorem polarized_sort {A B : Set Position} (f : Pair) {p : Position} (hp : p∈A ∩ B) :
    (f.polarize A B).low p=f.low p ∧ (f.polarize A B).high p=f.high p := by
  classical
  by_cases h : f.Flip A B p
  · simp only [low,high,left_both hp.1 hp.2 h,right_both hp.1 hp.2 h]
    exact ⟨min_comm ..,max_comm ..⟩
  · simp only [low,high,left_same (B := B) (f := f) hp.1 (fun hF => h hF.2),
      right_same hp.1 hp.2 h, and_self]

theorem left_nondecrease {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) {p : Position} (hp : p∈A) :
    f.left p ≤ (f.polarize A B).left p := by
  classical
  by_cases h : p∈B ∧ f.Flip A B p
  · rw [left_both hp h.1 h.2]
    exact (flip_highRight hL hR h.2).le
  · rw [left_same hp h]

/-- A right-side constraint at an exclusive child is met either by retaining the
left label, which is already larger, or by flipping the connected pair. -/
theorem right_child_after {A B : Set Position} {v : ℕ} {f : Pair}
    (hR : Filling B v f.right) {q : Position} (hq : q∈A ∩ B) {bit : Bool}
    (hA : bit::q∉A) (hB : bit::q∈B) : f.right (bit::q) < (f.polarize A B).left q := by
  classical
  by_cases h : f.Flip A B q
  · rw [left_both hq.1 hq.2 h]
    exact hR.edge bit q hB
  · rw [left_same hq.1 (by simp [h])]
    by_contra! he
    have hEdge := hR.edge bit q hB
    have hForce : f.Force A B q := ⟨hq,bit,hA,hB,by unfold low; omega⟩
    exact h ⟨q,hForce,.refl _⟩

theorem both_edges_after {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) {p : Position} {bit : Bool}
    (hp : p∈A ∩ B) (hq : bit::p∈A ∩ B) :
    (f.polarize A B).left (bit::p) < (f.polarize A B).left p ∧
      (f.polarize A B).right (bit::p) < (f.polarize A B).right p := by
  classical
  by_cases h : f.Link A B p (bit::p)
  · have hEq := flip_link h
    by_cases hs : f.Flip A B p
    · rw [left_both hp.1 hp.2 hs,right_both hp.1 hp.2 hs,
        left_both hq.1 hq.2 (hEq.mp hs),right_both hq.1 hq.2 (hEq.mp hs)]
      exact ⟨hR.edge bit p hq.2,hL.edge bit p hq.1⟩
    · have ht : ¬ f.Flip A B (bit::p) := fun h' => hs (hEq.mpr h')
      rw [left_same hp.1 (by simp [hs]),right_same hp.1 hp.2 hs,
        left_same hq.1 (by simp [ht]),right_same hq.1 hq.2 ht]
      exact ⟨hL.edge bit p hq.1,hR.edge bit p hq.2⟩
  · have hh : f.high (bit::p) < f.low p :=
      lt_of_not_ge (fun he => h ⟨hp,hq,⟨bit,rfl⟩,he⟩)
    constructor
    · rcases left_mem_values (A := A) (B := B) f (bit::p) with h₁|h₁ <;>
        rcases left_mem_values (A := A) (B := B) f p with h₂|h₂ <;>
        rw [h₁,h₂] <;> unfold high low at hh <;> omega
    · rcases right_mem_values f hq with h₁|h₁ <;>
        rcases right_mem_values f hp with h₂|h₂ <;>
        rw [h₁,h₂] <;> unfold high low at hh <;> omega

/-- Put the union on the limb with the weakly later parent slot. -/
theorem polarized_valid {A B : Set Position} {u v : ℕ} {f : Pair}
    (hcA : Closed A) (hcB : Closed B) (hvu : v≤u)
    (hL : Filling A u f.left) (hR : Filling B v f.right) :
    Filling (A ∪ B) u (f.polarize A B).left ∧ Filling (A ∩ B) v (f.polarize A B).right := by
  classical
  constructor
  · constructor
    · intro p hp
      have hA : p∉A := fun h => hp (Or.inl h)
      have hB : p∉B := fun h => hp (Or.inr h)
      rw [left_of_not_mem hA,hR.zero p hB]
    · intro p hp
      by_cases hA : p∈A
      · exact (hL.pos p hA).trans_le (left_nondecrease hL hR hA)
      · rw [left_of_not_mem hA]
        exact hR.pos p (hp.resolve_left hA)
    · intro hp
      by_cases hA : []∈A
      · by_cases hF : []∈B ∧ f.Flip A B []
        · rw [left_both hA hF.1 hF.2]
          exact (hR.root hF.1).trans_le hvu
        · rw [left_same hA hF]
          exact hL.root hA
      · rw [left_of_not_mem hA]
        exact (hR.root (hp.resolve_left hA)).trans_le hvu
    · intro bit p hq
      by_cases hA : bit::p∈A
      · have hpA := hcA hA
        by_cases hB : bit::p∈B
        · exact (both_edges_after hL hR ⟨hpA,hcB hB⟩ ⟨hA,hB⟩).1
        · rw [left_same hA (by simp [hB])]
          exact (hL.edge bit p hA).trans_le (left_nondecrease hL hR hpA)
      · have hB := hq.resolve_left hA
        rw [left_of_not_mem hA]
        by_cases hpA : p∈A
        · exact right_child_after hR ⟨hpA,hcB hB⟩ hA hB
        · rw [left_of_not_mem hpA]
          exact hR.edge bit p hB
  · constructor
    · exact fun _ hp => right_of_not_both hp
    · intro p hp
      rcases right_mem_values f hp with h|h
      · rw [h]; exact hL.pos p hp.1
      · rw [h]; exact hR.pos p hp.2
    · intro hp
      by_cases hF : f.Flip A B []
      · rw [right_both hp.1 hp.2 hF]
        exact (flip_highRight hL hR hF).trans (hR.root hp.2)
      · rw [right_same hp.1 hp.2 hF]
        exact hR.root hp.2
    · intro bit p hq
      exact (both_edges_after hL hR ⟨hcA hq.1,hcB hq.2⟩ hq).2

/-- Pointwise the pair is unchanged or exchanged, with zeros on both absent
positions. Consequently all event multiplicities, and not only their support,
are unchanged. -/
theorem polarized_values {A B : Set Position} {u v : ℕ} {f : Pair}
    (hL : Filling A u f.left) (hR : Filling B v f.right) (p : Position) :
    ((f.polarize A B).left p=f.left p ∧ (f.polarize A B).right p=f.right p) ∨
    ((f.polarize A B).left p=f.right p ∧ (f.polarize A B).right p=f.left p) := by
  classical
  by_cases hA : p∈A <;> by_cases hB : p∈B
  · by_cases hF : f.Flip A B p
    · exact Or.inr ⟨left_both hA hB hF,right_both hA hB hF⟩
    · exact Or.inl ⟨left_same hA (by simp [hF]),right_same hA hB hF⟩
  · exact Or.inl ⟨left_same hA (by simp [hB]),
      (right_of_not_both (A := A) (B := B) (fun h => hB h.2)).trans (hR.zero p hB).symm⟩
  · exact Or.inr ⟨left_of_not_mem hA,
      (right_of_not_both (A := A) (B := B) (fun h => hA h.1)).trans (hL.zero p hA).symm⟩
  · exact Or.inr ⟨left_of_not_mem hA,
      (right_of_not_both (A := A) (B := B) (fun h => hA h.1)).trans (hL.zero p hA).symm⟩

/-- The previous flip set is reconstructible from the new filling and the two
old shapes. In particular this comparison is an injection, even for ties. -/
theorem polarized_injective {A B : Set Position} {u v : ℕ} {f g : Pair}
    (hLf : Filling A u f.left) (hRf : Filling B v f.right)
    (hLg : Filling A u g.left) (hRg : Filling B v g.right)
    (he : f.polarize A B = g.polarize A B) : f=g := by
  classical
  have hs (p : Position) (hp : p∈A ∩ B) : f.low p=g.low p ∧ f.high p=g.high p := by
    have hf := polarized_sort f hp
    have hg := polarized_sort g hp
    rw [he] at hf
    exact ⟨hf.1.symm.trans hg.1,hf.2.symm.trans hg.2⟩
  have heR (p : Position) (hp : p∉A) : f.right p = g.right p := by
    have hf := congrArg (fun q : Pair => q.left p) he
    change (f.polarize A B).left p = (g.polarize A B).left p at hf
    rw [left_of_not_mem hp,left_of_not_mem hp] at hf
    exact hf
  have hLink : f.Link A B = g.Link A B := by
    funext p q
    apply propext
    unfold Link
    constructor <;> rintro ⟨hp,hq,hed,h⟩
    · exact ⟨hp,hq,hed, by rwa [←(hs p hp).1,←(hs q hq).2]⟩
    · exact ⟨hp,hq,hed, by rwa [(hs p hp).1,(hs q hq).2]⟩
  have hForce : f.Force A B = g.Force A B := by
    funext p
    apply propext
    unfold Force
    constructor <;> rintro ⟨hp,bit,hA,hB,h⟩
    · exact ⟨hp,bit,hA,hB,by rwa [←(hs p hp).1,←heR _ hA]⟩
    · exact ⟨hp,bit,hA,hB,by rwa [(hs p hp).1,heR _ hA]⟩
  have hFlip : f.Flip A B = g.Flip A B := by unfold Flip; rw [hLink,hForce]
  have hleft : f.left=g.left := by
    funext p
    by_cases hA : p∈A
    · by_cases h : p∈B ∧ f.Flip A B p
      · have hEq := congrArg (fun q : Pair => q.right p) he
        change (f.polarize A B).right p = (g.polarize A B).right p at hEq
        rw [right_both hA h.1 h.2,right_both hA h.1 (by simpa only [hFlip] using h.2)] at hEq
        exact hEq
      · have hEq := congrArg (fun q : Pair => q.left p) he
        change (f.polarize A B).left p = (g.polarize A B).left p at hEq
        rw [left_same hA h,left_same hA (by simpa only [hFlip] using h)] at hEq
        exact hEq
    · rw [hLf.zero p hA,hLg.zero p hA]
  have hright : f.right=g.right := by
    funext p
    by_cases hA : p∈A
    · by_cases hB : p∈B
      · by_cases h : f.Flip A B p
        · have hEq := congrArg (fun q : Pair => q.left p) he
          change (f.polarize A B).left p = (g.polarize A B).left p at hEq
          rw [left_both hA hB h,left_both hA hB (by simpa only [hFlip] using h)] at hEq
          exact hEq
        · have hEq := congrArg (fun q : Pair => q.right p) he
          change (f.polarize A B).right p = (g.polarize A B).right p at hEq
          rw [right_same hA hB h,right_same hA hB (by simpa only [hFlip] using h)] at hEq
          exact hEq
      · rw [hRf.zero p hB,hRg.zero p hB]
    · exact heR p hA
  cases f
  cases g
  cases hleft
  cases hright
  rfl

end Pair

#print axioms Pair.polarized_valid
#print axioms Pair.polarized_injective
end DickeyRosenberg
