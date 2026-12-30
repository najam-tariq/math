import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

namespace LocalSquares

open Finset
open scoped BigOperators

abbrev V (m : ℕ) := Fin (12*m)
abbrev Sector (m : ℕ) := Fin (4*m)
abbrev Spin (m : ℕ) := V m → Bool

def next {m : ℕ} (e : V m) : V m :=
  if h : e.val+1 < 12*m then ⟨e.val+1,h⟩ else ⟨0,by omega⟩

def atOffset {m : ℕ} (e : V m) (d : ℕ) : V m :=
  ⟨(e.val+d)%(12*m),Nat.mod_lt _ (by have := e.isLt; omega)⟩

theorem atOffset_zero {m : ℕ} (e : V m) : atOffset e 0=e := by
  apply Fin.ext
  simp [atOffset,Nat.mod_eq_of_lt e.isLt]

theorem atOffset_val_small {m : ℕ} (e : V m) (d : ℕ) (h : e.val+d < 12*m) :
    (atOffset e d).val=e.val+d := Nat.mod_eq_of_lt h

theorem atOffset_val_wrap {m : ℕ} (e : V m) (d : ℕ) (h₁ : 12*m ≤ e.val+d)
    (h₂ : e.val+d < 24*m) : (atOffset e d).val=e.val+d-12*m := by
  unfold atOffset
  simp only
  rw [Nat.mod_eq_sub_mod h₁, Nat.mod_eq_of_lt (by omega)]

theorem atOffset_succ {m : ℕ} (e : V m) (d : ℕ) :
    atOffset e (d+1)=next (atOffset e d) := by
  apply Fin.ext
  simp only [atOffset,next]
  rw [←Nat.add_assoc,←Nat.mod_add_mod (e.val+d) (12*m) 1]
  have h := (atOffset e d).isLt
  split
  next ht => exact Nat.mod_eq_of_lt ht
  next ht =>
    have he : (e.val+d)%(12*m)+1=12*m := by
      change (e.val+d)%(12*m)<12*m at h
      omega
    change ((e.val+d)%(12*m)+1)%(12*m)=0
    rw [he,Nat.mod_self]

def lastEdge {m : ℕ} (e : V m) : Bool := decide (e.val+1=12*m)

def bad {m : ℕ} (s : Spin m) (e : V m) : Bool :=
  Bool.xor (Bool.xor (s e) (s (next e))) (lastEdge e)

def flip {m : ℕ} (s : Spin m) (o : Bool) : Spin m := fun v=>Bool.xor (s v) o

theorem bad_flip {m : ℕ} (s : Spin m) (o : Bool) (e : V m) :
    bad (flip s o) e=bad s e := by
  unfold bad flip
  cases s e <;> cases s (next e) <;> cases o <;> rfl

def oneSpin {m : ℕ} (cut : V m) : Spin m := fun i=>decide (cut.val < i.val)

def tripleSpin {m : ℕ} (a b c : V m) : Spin m :=
  fun i=>Bool.xor (oneSpin a i) (Bool.xor (oneSpin b i) (oneSpin c i))

theorem bad_oneSpin {m : ℕ} (c e : V m) :
    bad (oneSpin c) e=decide (c=e) := by
  unfold bad oneSpin lastEdge
  by_cases h : e.val+1 < 12*m
  · simp only [next,dif_pos h,decide_eq_false (by omega : e.val+1≠12*m)]
    have hce : c=e ↔ c.val=e.val := Fin.ext_iff
    by_cases h₁ : c.val < e.val
    · simp [h₁,show c.val<e.val+1 by omega,hce,show c.val≠e.val by omega]
    · by_cases h₂ : c.val=e.val
      · simp [h₂,hce]
      · simp [h₁,hce,h₂,show ¬ c.val<e.val+1 by omega]
  · have hEq : e.val+1=12*m := by omega
    have hce : c=e ↔ c.val=e.val := Fin.ext_iff
    simp only [next,hEq,decide_true,hce,Bool.xor_true]
    by_cases hc : c.val<e.val
    · simp [hc,show c.val≠e.val by omega]
    · have he : c.val=e.val := by omega
      simp [he]

theorem bad_xor3 {m : ℕ} (a b c : Spin m) (e : V m) :
    bad (fun i=>Bool.xor (a i) (Bool.xor (b i) (c i))) e =
      Bool.xor (bad a e) (Bool.xor (bad b e) (bad c e)) := by
  dsimp only [bad]
  cases a e <;> cases a (next e) <;> cases b e <;> cases b (next e) <;>
    cases c e <;> cases c (next e) <;> cases lastEdge e <;> rfl

theorem bad_tripleSpin {m : ℕ} (a b c e : V m) :
    bad (tripleSpin a b c) e =
      Bool.xor (decide (a=e)) (Bool.xor (decide (b=e)) (decide (c=e))) := by
  unfold tripleSpin
  rw [bad_xor3,bad_oneSpin,bad_oneSpin,bad_oneSpin]

def cut₀ {m : ℕ} (t : Sector m) : V m := ⟨t.val,by have := t.isLt; omega⟩
def cut₁ {m : ℕ} (t : Sector m) : V m := ⟨t.val+4*m,by have := t.isLt; omega⟩
def cut₂ {m : ℕ} (t : Sector m) : V m := ⟨t.val+8*m,by have := t.isLt; omega⟩

def three {m : ℕ} (t : Sector m) : Spin m := tripleSpin (cut₀ t) (cut₁ t) (cut₂ t)

def arcVertices {m : ℕ} (e : V m) (len : ℕ) : Set (V m) :=
  {v | ∃ k ≤ len, atOffset e k=v}

def arcEdges {m : ℕ} (e : V m) (len : ℕ) : Set (V m) :=
  {v | ∃ k < len, atOffset e k=v}

theorem arc_pair {m : ℕ} (s a b : V m) (l : ℕ) (hl : l ≤ 4*m)
    (ha : a ∈ arcEdges s l) (hb : b ∈ arcEdges s l) :
    (a.val < b.val+4*m ∧ b.val < a.val+4*m) ∨
      (a.val+8*m < b.val ∨ b.val+8*m < a.val) := by
  obtain ⟨ka,hka,rfl⟩ := ha
  obtain ⟨kb,hkb,rfl⟩ := hb
  by_cases h₁ : s.val+ka < 12*m
  · rw [atOffset_val_small _ _ h₁]
    by_cases h₂ : s.val+kb < 12*m
    · rw [atOffset_val_small _ _ h₂]
      omega
    · rw [atOffset_val_wrap _ _ (by omega) (by omega)]
      omega
  · rw [atOffset_val_wrap _ _ (by omega) (by omega)]
    by_cases h₂ : s.val+kb < 12*m
    · rw [atOffset_val_small _ _ h₂]
      omega
    · rw [atOffset_val_wrap _ _ (by omega) (by omega)]
      omega

theorem no_two_cuts {m : ℕ} (t : Sector m) (s : V m) (l : ℕ) (hl : l ≤ 4*m) :
    (cut₀ t ∈ arcEdges s l → cut₁ t ∉ arcEdges s l ∧ cut₂ t ∉ arcEdges s l) ∧
      (cut₁ t ∈ arcEdges s l → cut₂ t ∉ arcEdges s l) := by
  refine ⟨fun h₀=>⟨fun h₁=>?_,fun h₂=>?_⟩,fun h₁ h₂=>?_⟩
  · have h := arc_pair s _ _ l hl h₀ h₁
    simp only [cut₀,cut₁] at h
    omega
  · have h := arc_pair s _ _ l hl h₀ h₂
    simp only [cut₀,cut₂] at h
    omega
  · have h := arc_pair s _ _ l hl h₁ h₂
    simp only [cut₁,cut₂] at h
    omega

theorem same_arc_spin {m : ℕ} (a b : Spin m) (s : V m) (l : ℕ)
    (h : ∀ v ∈ arcEdges s l, bad a v=bad b v) :
    ∃ o : Bool, ∀ v ∈ arcVertices s l, a v=flip b o v := by
  let o := Bool.xor (a s) (b s)
  refine ⟨o,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  induction k with
  | zero =>
    rw [atOffset_zero]
    unfold o flip
    cases a s <;> cases b s <;> rfl
  | succ k ih =>
    have hstep : atOffset s k ∈ arcEdges s l := ⟨k,by omega,rfl⟩
    have hs := h _ hstep
    have hi := ih (by omega)
    rw [atOffset_succ]
    unfold bad at hs
    unfold flip at hi ⊢
    have hbool : ∀ (p q r t z o : Bool),
        Bool.xor (Bool.xor p r) z = Bool.xor (Bool.xor q t) z →
        p=Bool.xor q o → r=Bool.xor t o := by decide
    exact hbool _ _ _ _ _ _ hs hi

theorem three_agrees_with_one {m : ℕ} (t : Sector m) (s : V m) (l : ℕ) (hl : l ≤ 4*m) :
    (∃ o, ∀ v ∈ arcVertices s l, three t v=flip (oneSpin (cut₀ t)) o v) ∨
    (∃ o, ∀ v ∈ arcVertices s l, three t v=flip (oneSpin (cut₁ t)) o v) ∨
    (∃ o, ∀ v ∈ arcVertices s l, three t v=flip (oneSpin (cut₂ t)) o v) := by
  have h := no_two_cuts t s l hl
  by_cases ha : cut₀ t ∈ arcEdges s l
  · refine Or.inl (same_arc_spin _ _ _ _ (fun v hv=>?_))
    have hb : cut₁ t≠v := fun e=>h.1 ha |>.1 (e.symm ▸ hv)
    have hc : cut₂ t≠v := fun e=>h.1 ha |>.2 (e.symm ▸ hv)
    simp [three,bad_tripleSpin,bad_oneSpin,hb,hc]
  · have hz (v) (hv : v ∈ arcEdges s l) : cut₀ t≠v := fun e=>ha (e.symm ▸ hv)
    by_cases hb : cut₁ t ∈ arcEdges s l
    · refine Or.inr (Or.inl (same_arc_spin _ _ _ _ (fun v hv=>?_)))
      have hc : cut₂ t≠v := fun e=>h.2 hb (e.symm ▸ hv)
      simp [three,bad_tripleSpin,bad_oneSpin,hz v hv,hc]
    · refine Or.inr (Or.inr (same_arc_spin _ _ _ _ (fun v hv=>?_)))
      have hc : cut₁ t≠v := fun e=>hb (e.symm ▸ hv)
      simp [three,bad_tripleSpin,bad_oneSpin,hz v hv,hc]

#print axioms three_agrees_with_one
end LocalSquares
