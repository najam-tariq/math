import NT.Combinatorics.DickeyRosenberg.Conclusion

namespace DickeyRosenberg
open Set

/-- Standard no-ties filling: right subtree, left subtree, then root,
using consecutively numbered slots after b. -/
def serial : Tree → ℕ → Position → ℕ
  | .leaf, _ => fun _ => 0
  | .fork A B, b => graft (b+A.internal+B.internal+1)
      (serial A (b+B.internal)) (serial B b)

@[simp] theorem serial_used (T : Tree) (b : ℕ) :
    used T.positions (serial T b) = Ioc b (b+T.internal) := by
  induction T generalizing b with
  | leaf => ext j; simp [Tree.positions,Tree.internal,used]
  | fork A B ha hb =>
    rw [serial,used_graft,ha,hb]
    ext j
    simp only [mem_union,mem_singleton_iff,mem_Ioc,Tree.internal]
    omega

theorem serial_filling (T : Tree) (b cap : ℕ) (hb : b+T.internal<cap) :
    Filling T.positions cap (serial T b) := by
  induction T generalizing b cap with
  | leaf =>
    constructor
    · intros; rfl
    · intro p hp; exact (Tree.mem_leaf p hp).elim
    · intro hp; exact (Tree.mem_leaf [] hp).elim
    · intro p q hp; exact (Tree.mem_leaf _ hp).elim
  | fork A B ha hB =>
    rw [serial]
    have he := hb
    change b+(A.internal+B.internal+1)<cap at he
    exact graft_filling (by omega) (by omega) (ha _ _ (by omega)) (hB _ _ (by omega))

def edgeSlots (b n : ℕ) : Set ℕ := Ioc b (b+n)

theorem cap_card_strict {α β : Type} [Finite β] (f : α → β) (hf : Function.Injective f)
    (hS : ¬ Function.Surjective f) : Nat.card α<Nat.card β := by
  have h := Nat.card_le_card_of_injective f hf
  apply lt_of_le_of_ne h
  intro he
  exact hS ((Nat.bijective_iff_injective_and_card f).2 ⟨hf,he⟩).2

theorem position_outside {A B : Tree} (h : A.size<B.size) :
    ∃ p, p∈B.positions ∧ p∉A.positions := by
  by_contra! hn
  let e : B.positions → A.positions := fun p => ⟨p.val,hn p.val p.property⟩
  have hf : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun v : A.positions => v.val) he)
  have hh := Nat.card_le_card_of_injective e hf
  rw [positions_count,positions_count] at hh
  have hA := A.size_eq_internal
  have hB := B.size_eq_internal
  omega

def serialStrict (A B : Tree) : Prop :=
  A.internal=B.internal ∧
  ∀ b cap : ℕ, b+A.internal < cap →
    Nat.card (Filled A cap (edgeSlots b A.internal)) <
      Nat.card (Filled B cap (edgeSlots b A.internal))

theorem serialStrict_trans {A B C : Tree} (hAB : serialStrict A B) (hBC : B ≼ₕ C)
    (hn : B.internal=C.internal) : serialStrict A C := by
  refine ⟨hAB.1.trans hn,fun b cap hcap => (hAB.2 b cap hcap).trans_le ?_⟩
  let e := (hBC cap (edgeSlots b A.internal)).some
  exact Nat.card_le_card_of_injective e e.injective

theorem serialStrict_pre {A B C : Tree} (hAB : A ≼ₕ B) (hn : A.internal=B.internal)
    (hBC : serialStrict B C) : serialStrict A C := by
  refine ⟨hn.trans hBC.1,?_⟩
  intro b cap hc
  rw [hn] at hc ⊢
  let e := (hAB cap (edgeSlots b B.internal)).some
  exact (Nat.card_le_card_of_injective e e.injective).trans_lt (hBC.2 b cap hc)

theorem serialStrict_inner {A B C : Tree} {p : Position} (hp : p∈B.positions) (hA : p∉A.positions) :
    serialStrict (.fork A (.fork B C)) (.fork (A.join B) (.fork (A.meet B) C)) := by
  let X := Tree.fork A (.fork B C)
  let Y := Tree.fork (A.join B) (.fork (A.meet B) C)
  have hSize : Y.internal=X.internal := by
    have hs := A.sizes_join_meet B
    simp only [Tree.size_eq_internal] at hs
    dsimp [X,Y,Tree.internal]
    omega
  refine ⟨hSize.symm,?_⟩
  intro b cap hcap
  let S := edgeSlots b X.internal
  let e : Filled X cap S → Filled Y cap S := polarInnerMap A B C
  have he : Function.Injective e := polarInnerMap_injective A B C
  apply cap_card_strict e he
  intro hs
  let g : Filled Y cap S := ⟨serial Y b,serial_filling Y b cap (by rwa [hSize]),
    by simp only [serial_used,hSize,S,edgeSlots]⟩
  obtain ⟨f,hf⟩ := hs g
  let t := limb f.val true
  let q : Pair := ⟨limb f.val false,limb t false⟩
  let q' := q.polarize A.positions B.positions
  let D := Tree.fork (A.meet B) C
  have heq : graft (f.val []) q'.left (graft (t []) q'.right (limb t true)) =
      graft (b+(A.join B).internal+D.internal+1)
        (serial (A.join B) (b+D.internal)) (serial D b) := congrArg Subtype.val hf
  have hh := graft_inj heq
  have hAprime : p∈(A.join B).positions := by rw [Tree.positions_join]; exact Or.inr hp
  have hq : b+D.internal < q'.left p := by
    have he' := congrFun hh.2.1 p
    rw [he']
    have hu : serial (A.join B) (b+D.internal) p ∈
        used (A.join B).positions (serial (A.join B) (b+D.internal)) := ⟨p,hAprime,rfl⟩
    rw [serial_used] at hu
    exact hu.1
  have ht : t [] = b+D.internal := by
    have hh' := congrFun hh.2.2 []
    rw [graft_root] at hh'
    change t [] = graft (b+(A.meet B).internal+C.internal+1) _ _ [] at hh'
    rw [graft_root] at hh'
    dsimp [D,Tree.internal]
    omega
  have hh' : q'.left p=q.right p := Pair.left_of_not_mem hA
  have hint := split_filling (split_filling f.property.1).2.2.2
  have hbound : q.right p<t [] := hint.2.2.1.bound B.closed hp
  omega

#print axioms serialStrict_inner
end DickeyRosenberg
