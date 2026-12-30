import Mathlib

namespace AKLT

open Set Function
open scoped BigOperators

abbrev Axis (d : ℕ) := Fin (d+1)
abbrev Base (d : ℕ) := Axis d → ℤ
abbrev Layer (r : ℕ) := Fin (r+1)
abbrev PortIndex (d : ℕ) := Fin (2*d+2)

inductive Site (d r : ℕ)
  | hub (x : Base d)
  | node (x : Base d) (i : Axis d) (k : Layer r) (right : Bool) (a : PortIndex d)

namespace Site
variable {d r : ℕ}

noncomputable def unit (i : Axis d) : Base d := Pi.single i 1

def first : Layer r := 0
def last : Layer r := Fin.last r

/-- The two bridges meeting hubs, with the anchor of an incoming
chain one coarse unit behind its destination. -/
noncomputable def hubPort (x y : Base d) (i : Axis d) (k : Layer r) (side : Bool)
    (a : PortIndex d) : Prop :=
  a=0 ∧ if side then k=last ∧ x=y+unit i else k=first ∧ x=y

/-- Left–right edges belong to the complete bipartite piece except
for the port pair, which is replaced by the connecting bridges. -/
def portLink (k l : Layer r) (a b : PortIndex d) : Prop :=
  (k=l ∧ ¬(a=0 ∧ b=0)) ∨ (l.val+1=k.val ∧ a=0 ∧ b=0)

noncomputable def Adj : Site d r → Site d r → Prop
  | hub _, hub _ => False
  | hub x, node y i k s a => hubPort x y i k s a
  | node y i k s a, hub x => hubPort x y i k s a
  | node x i k s a, node y j l t b =>
    x=y ∧ i=j ∧ match s,t with
    | false,true => portLink k l a b
    | true,false => portLink l k b a
    | _,_ => False

noncomputable def lattice (d r : ℕ) : SimpleGraph (Site d r) where
  Adj := Adj
  symm := by
    intro u v h
    cases u with
    | hub x => cases v <;> exact h
    | node x i k s a =>
      cases v with
      | hub y => exact h
      | node y j l t b =>
        obtain ⟨hxy,hij,hst⟩ := h
        exact ⟨hxy.symm,hij.symm,by cases s <;> cases t <;> exact hst⟩
  loopless := by
    constructor
    intro v h
    cases v with
    | hub x => exact h
    | node x i k s a =>
      have hst := h.2.2
      cases s <;> exact hst

noncomputable def leftBridge (x : Base d) (i : Axis d) (k : Layer r) : Site d r :=
  if hk : k.val=0 then hub x else node x i ⟨k.val-1,by omega⟩ true 0

noncomputable def rightBridge (x : Base d) (i : Axis d) (k : Layer r) : Site d r :=
  if hk : k.val+1 < r+1 then node x i ⟨k.val+1,hk⟩ false 0 else hub (x+unit i)

noncomputable def leftNeighbor (x : Base d) (i : Axis d) (k : Layer r)
    (a b : PortIndex d) : Site d r :=
  if a=0 ∧ b=0 then leftBridge x i k else node x i k true b

noncomputable def rightNeighbor (x : Base d) (i : Axis d) (k : Layer r)
    (a b : PortIndex d) : Site d r :=
  if a=0 ∧ b=0 then rightBridge x i k else node x i k false b

noncomputable def hubNeighbor (x : Base d) (p : Bool × Axis d) : Site d r :=
  if p.1 then node (x-unit p.2) p.2 last true 0 else node x p.2 first false 0

theorem hubNeighbor_spec (x : Base d) (v : Site d r) :
    Adj (hub x) v ↔ v ∈ range (hubNeighbor x) := by
  classical
  cases v with
  | hub y =>
    change False ↔ ∃ p, hubNeighbor x p=hub y
    constructor
    · exact False.elim
    · rintro ⟨⟨s,i⟩,h⟩
      cases s <;> simp [hubNeighbor] at h
  | node y i k s a =>
    change hubPort x y i k s a ↔ ∃ p, hubNeighbor x p=node y i k s a
    constructor
    · rintro ⟨rfl,h⟩
      cases s
      · change k=first ∧ x=y at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨(false,i),rfl⟩
      · change k=last ∧ x=y+unit i at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨(true,i),by simp [hubNeighbor]⟩
    · rintro ⟨⟨t,j⟩,h⟩
      cases t <;> simp [hubNeighbor] at h
      · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
        simp [hubPort]
      · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
        simp [hubPort]

theorem leftNeighbor_spec (x : Base d) (i : Axis d) (k : Layer r)
    (a : PortIndex d) (v : Site d r) :
    Adj (node x i k false a) v ↔ v ∈ range (leftNeighbor x i k a) := by
  classical
  cases v with
  | hub y =>
    change hubPort y x i k false a ↔ ∃ b, leftNeighbor x i k a b=hub y
    constructor
    · rintro ⟨rfl,h⟩
      change k=first ∧ y=x at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨0,by simp [leftNeighbor,leftBridge,first]⟩
    · rintro ⟨b,h⟩
      unfold leftNeighbor at h
      split at h
      · rename_i hab
        unfold leftBridge at h
        split at h
        · rename_i hk
          exact ⟨hab.1,Fin.ext hk,(Site.hub.inj h).symm⟩
        · cases h
      · cases h
  | node y j l t b =>
    constructor
    · intro h
      obtain ⟨rfl,rfl,ht⟩ := h
      cases t
      · exact ht.elim
      · change portLink k l a b at ht
        rcases ht with ⟨rfl,hn⟩|⟨hl,rfl,rfl⟩
        · exact ⟨b,by simp [leftNeighbor,hn]⟩
        · have hk : k.val≠0 := by omega
          have he : (⟨k.val-1,by omega⟩ : Layer r)=l := Fin.ext (by change k.val-1=l.val; omega)
          exact ⟨0,by simp [leftNeighbor,leftBridge,hk,he]⟩
    · rintro ⟨c,h⟩
      unfold leftNeighbor at h
      split at h
      · rename_i ha
        unfold leftBridge at h
        split at h
        · cases h
        · rename_i hk
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Site.node.inj h
          exact ⟨rfl,rfl,Or.inr ⟨by change k.val-1+1=k.val; omega,ha.1,rfl⟩⟩
      · rename_i hn
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Site.node.inj h
        exact ⟨rfl,rfl,Or.inl ⟨rfl,hn⟩⟩

theorem rightNeighbor_spec (x : Base d) (i : Axis d) (k : Layer r)
    (a : PortIndex d) (v : Site d r) :
    Adj (node x i k true a) v ↔ v ∈ range (rightNeighbor x i k a) := by
  classical
  cases v with
  | hub y =>
    change hubPort y x i k true a ↔ ∃ b, rightNeighbor x i k a b=hub y
    constructor
    · rintro ⟨rfl,h⟩
      change k=last ∧ y=x+unit i at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨0,by simp [rightNeighbor,rightBridge,last]⟩
    · rintro ⟨b,h⟩
      unfold rightNeighbor at h
      split at h
      · rename_i hab
        unfold rightBridge at h
        split at h
        · cases h
        · rename_i hk
          refine ⟨hab.1,?_,(Site.hub.inj h).symm⟩
          apply Fin.ext
          change k.val=r
          have := k.isLt
          omega
      · cases h
  | node y j l t b =>
    constructor
    · intro h
      obtain ⟨rfl,rfl,ht⟩ := h
      cases t
      · change portLink l k b a at ht
        rcases ht with ⟨rfl,hn⟩|⟨hl,rfl,rfl⟩
        · have hab : ¬(a=0 ∧ b=0) := fun h => hn ⟨h.2,h.1⟩
          exact ⟨b,by simp [rightNeighbor,hab]⟩
        · have hk : k.val+1<r+1 := hl ▸ l.isLt
          have he : (⟨k.val+1,hk⟩ : Layer r)=l := Fin.ext hl
          exact ⟨0,by simp [rightNeighbor,rightBridge,hk,he]⟩
      · exact ht.elim
    · rintro ⟨c,h⟩
      unfold rightNeighbor at h
      split at h
      · rename_i ha
        unfold rightBridge at h
        split at h
        · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Site.node.inj h
          exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl,ha.1⟩⟩
        · cases h
      · rename_i hn
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Site.node.inj h
        exact ⟨rfl,rfl,Or.inl ⟨rfl,fun h => hn ⟨h.2,h.1⟩⟩⟩

theorem hubNeighbor_injective (x : Base d) :
    Injective (hubNeighbor x : Bool × Axis d → Site d r) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  cases s <;> cases t <;> simp [hubNeighbor] at h ⊢
  all_goals aesop

theorem leftNeighbor_injective (x : Base d) (i : Axis d) (k : Layer r)
    (a : PortIndex d) : Injective (leftNeighbor x i k a) := by
  intro b c h
  unfold leftNeighbor at h
  split at h <;> split at h
  · rename_i h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · unfold leftBridge at h
    split at h
    · cases h
    · have hk := (Site.node.inj h).2.2.1
      have hv := congrArg Fin.val hk
      change k.val-1=k.val at hv
      omega
  · unfold leftBridge at h
    split at h
    · cases h
    · rename_i hk
      have hv := congrArg Fin.val (Site.node.inj h).2.2.1
      change k.val=k.val-1 at hv
      omega
  · exact (Site.node.inj h).2.2.2.2

theorem rightNeighbor_injective (x : Base d) (i : Axis d) (k : Layer r)
    (a : PortIndex d) : Injective (rightNeighbor x i k a) := by
  intro b c h
  unfold rightNeighbor at h
  split at h <;> split at h
  · rename_i h₁ h₂
    exact h₁.2.trans h₂.2.symm
  · unfold rightBridge at h
    split at h
    · have hv := congrArg Fin.val (Site.node.inj h).2.2.1
      change k.val+1=k.val at hv
      omega
    · cases h
  · unfold rightBridge at h
    split at h
    · have hv := congrArg Fin.val (Site.node.inj h).2.2.1
      change k.val=k.val+1 at hv
      omega
    · cases h
  · exact (Site.node.inj h).2.2.2.2

theorem exact_neighbors (v : Site d r) :
    ∃ f : PortIndex d → Site d r, Injective f ∧ (lattice d r).neighborSet v=range f := by
  classical
  cases v with
  | hub x =>
    let E := Fintype.equivOfCardEq (α:=PortIndex d) (β:=Bool × Axis d) (by simp; omega)
    refine ⟨hubNeighbor x ∘ E,(hubNeighbor_injective x).comp E.injective,?_⟩
    rw [range_comp, E.surjective.range_eq, image_univ]
    ext y
    exact hubNeighbor_spec x y
  | node x i k s a =>
    cases s
    · exact ⟨leftNeighbor x i k a,leftNeighbor_injective x i k a,
        Set.ext fun y => leftNeighbor_spec x i k a y⟩
    · exact ⟨rightNeighbor x i k a,rightNeighbor_injective x i k a,
        Set.ext fun y => rightNeighbor_spec x i k a y⟩

/-- Every vertex, including both ports of every piece, has exactly
2(d+1) different neighbors. -/
theorem degree_exact (v : Site d r) :
    Nat.card ((lattice d r).neighborSet v) = 2*(d+1) := by
  obtain ⟨f,hf,h⟩ := exact_neighbors v
  rw [h,Nat.card_congr (Equiv.ofInjective f hf).symm]
  simp
  omega

noncomputable def parity (x : Base d) : ZMod 2 := ∑ i, (x i : ZMod 2)

theorem parity_add_unit (x : Base d) (i : Axis d) :
    parity (x+unit i)=parity x+1 := by
  unfold parity
  simp only [Pi.add_apply,Int.cast_add,Finset.sum_add_distrib]
  congr 1
  simp [unit,Pi.single_apply]

noncomputable def color : Site d r → ZMod 2
  | hub x => parity x
  | node x _ _ false _ => parity x+1
  | node x _ _ true _ => parity x

theorem opposite_of_adj {v w : Site d r} (h : (lattice d r).Adj v w) :
    color v ≠ color w := by
  change Adj v w at h
  cases v with
  | hub x =>
    cases w with
    | hub y => exact h.elim
    | node y j l t b =>
      cases t
      · obtain ⟨_,_,rfl⟩ : b=0 ∧ l=first ∧ x=y := h
        simp [color]
      · obtain ⟨_,_,rfl⟩ : b=0 ∧ l=last ∧ x=y+unit j := h
        simp [color,parity_add_unit]
  | node x i k s a =>
    cases w with
    | hub y =>
      cases s
      · obtain ⟨_,_,rfl⟩ : a=0 ∧ k=first ∧ y=x := h
        simp [color]
      · obtain ⟨_,_,rfl⟩ : a=0 ∧ k=last ∧ y=x+unit i := h
        simp [color,parity_add_unit]
    | node y j l t b =>
      obtain ⟨rfl,_,hst⟩ := h
      cases s <;> cases t <;> first | exact hst.elim | simp [color]


end Site

end AKLT
