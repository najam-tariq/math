import NT.Combinatorics.DickeyRosenberg.Polarization

namespace DickeyRosenberg
open Set

inductive Tree
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq

namespace Tree

def size : Tree → ℕ
  | .leaf => 1
  | .fork A B => size A + size B

def internal : Tree → ℕ
  | .leaf => 0
  | .fork A B => internal A + internal B + 1

theorem size_eq_internal (t : Tree) : t.size=t.internal+1 := by
  induction t with
  | leaf => rfl
  | fork a b ha hb => simp only [size,internal,ha,hb]; omega

theorem size_pos (t : Tree) : 0<t.size := by rw [size_eq_internal]; omega

def positions : Tree → Set Position
  | .leaf => ∅
  | .fork A B => {[]} ∪ ((fun p : Position => p++[false]) '' A.positions) ∪
    ((fun p : Position => p++[true]) '' B.positions)

@[simp] theorem mem_leaf (p : Position) : p∉Tree.leaf.positions := by simp [positions]
@[simp] theorem mem_fork_root (A B : Tree) : []∈(fork A B).positions := by simp [positions]

@[simp] theorem mem_fork_false (A B : Tree) (p : Position) :
    p++[false]∈(fork A B).positions ↔ p∈A.positions := by
  simp [positions,Set.mem_image, List.append_cancel_right_eq]

@[simp] theorem mem_fork_true (A B : Tree) (p : Position) :
    p++[true]∈(fork A B).positions ↔ p∈B.positions := by
  simp [positions,Set.mem_image, List.append_cancel_right_eq]

theorem cases_position {P : Position → Prop} (h₀ : P [])
    (hF : ∀ p, P (p++[false])) (hT : ∀ p, P (p++[true])) (p : Position) : P p := by
  induction p using List.reverseRecOn with
  | nil => exact h₀
  | append_singleton p bit _ => cases bit; exact hF p; exact hT p

theorem closed (t : Tree) : Closed t.positions := by
  induction t with
  | leaf => intro bit p h; exact (mem_leaf _ h).elim
  | fork A B hA hB =>
    intro bit p
    revert p
    apply cases_position
    · simp
    · intro p h
      change (bit::p)++[false] ∈ (fork A B).positions at h
      exact (mem_fork_false ..).2 (hA ((mem_fork_false ..).1 h))
    · intro p h
      change (bit::p)++[true] ∈ (fork A B).positions at h
      exact (mem_fork_true ..).2 (hB ((mem_fork_true ..).1 h))

theorem positions_finite (t : Tree) : t.positions.Finite := by
  induction t with
  | leaf => exact finite_empty
  | fork A B hA hB => exact ((finite_singleton _).union (hA.image _)).union (hB.image _)

theorem positions_injective : Function.Injective positions := by
  intro a
  induction a with
  | leaf =>
    intro b h
    cases b with
    | leaf => rfl
    | fork b c => exact ((mem_leaf []) (h ▸ mem_fork_root b c)).elim
  | fork a₁ a₂ h₁ h₂ =>
    intro b h
    cases b with
    | leaf => exact ((mem_leaf []) (h ▸ mem_fork_root a₁ a₂)).elim
    | fork b₁ b₂ =>
      have e₁ : a₁.positions=b₁.positions := by
        ext p
        rw [←mem_fork_false a₁ a₂,←mem_fork_false b₁ b₂,h]
      have e₂ : a₂.positions=b₂.positions := by
        ext p
        rw [←mem_fork_true a₁ a₂,←mem_fork_true b₁ b₂,h]
      rw [h₁ e₁,h₂ e₂]

def join : Tree → Tree → Tree
  | .leaf, b => b
  | a, .leaf => a
  | .fork a b, .fork c d => .fork (join a c) (join b d)

def meet : Tree → Tree → Tree
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .fork a b, .fork c d => .fork (meet a c) (meet b d)

@[simp] theorem positions_join (A B : Tree) :
    (A.join B).positions=A.positions ∪ B.positions := by
  induction A generalizing B with
  | leaf => simp [join,positions]
  | fork a b ha hb =>
    cases B with
    | leaf => simp [join,positions]
    | fork c d =>
      ext p
      refine cases_position (P := fun p => p∈((fork a b).join (fork c d)).positions ↔
        p∈(fork a b).positions ∪ (fork c d).positions) ?_ ?_ ?_ p
      · simp [join]
      · intro q
        simp only [join,mem_union,mem_fork_false,ha]
      · intro q
        simp only [join,mem_union,mem_fork_true,hb]

@[simp] theorem positions_meet (A B : Tree) :
    (A.meet B).positions=A.positions ∩ B.positions := by
  induction A generalizing B with
  | leaf => simp [meet,positions]
  | fork a b ha hb =>
    cases B with
    | leaf => simp [meet,positions]
    | fork c d =>
      ext p
      refine cases_position (P := fun p => p∈((fork a b).meet (fork c d)).positions ↔
        p∈(fork a b).positions ∩ (fork c d).positions) ?_ ?_ ?_ p
      · simp [meet]
      · intro q
        simp only [meet,mem_inter_iff,mem_fork_false,ha]
      · intro q
        simp only [meet,mem_inter_iff,mem_fork_true,hb]

theorem sizes_join_meet (A B : Tree) :
    (A.join B).size+(A.meet B).size=A.size+B.size := by
  induction A generalizing B with
  | leaf => simp [join,meet,size,Nat.add_comm]
  | fork a b ha hb =>
    cases B with
    | leaf => rfl
    | fork c d =>
      simp only [join,meet,size]
      have hx := ha c
      have hy := hb d
      omega

def mirror : Tree → Tree
  | .leaf => .leaf
  | .fork A B => .fork B.mirror A.mirror

@[simp] theorem size_mirror (A : Tree) : A.mirror.size=A.size := by
  induction A with
  | leaf => rfl
  | fork a b ha hb => simp [mirror,size,ha,hb,Nat.add_comm]

theorem mirror_involutive (A : Tree) : A.mirror.mirror=A := by
  induction A with
  | leaf => rfl
  | fork a b ha hb => simp [mirror,ha,hb]

end Tree
end DickeyRosenberg
