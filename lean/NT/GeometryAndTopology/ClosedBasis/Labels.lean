import Mathlib

open Finset Filter Topology Set

namespace FGBasis

noncomputable section

variable {C : Type*} [DecidableEq C]

/-- Integral weighted simple multicurves, encoded by their positive
weights and pairwise compatible finite support. Compatibility means
zero geometric intersection, and includes coincident isotopy classes. -/
def Label (compatible : C → C → Prop) :=
  {w : C →₀ ℕ // (w.support : Set C).Pairwise compatible}

def Pinch (compatible : C → C → Prop) :=
  {s : Finset C // s.Nonempty ∧ (s : Set C).Pairwise compatible}

def Away {compatible : C → C → Prop} (l : Pinch compatible) (x : Label compatible) : Prop :=
  ∀ a ∈ l.val, ∀ b ∈ x.val.support, compatible a b

def Pants (compatible : C → C → Prop) (P : Finset C) : Prop :=
  P.card=3 ∧ (P : Set C).Pairwise compatible ∧
  ∀ x : C, (∀ p ∈ P, compatible x p) → x∈P

def weightsOf (P : Finset C) (n : ℕ) : C →₀ ℕ :=
  Finsupp.onFinset P (fun x => if x∈P then n else 0) (by
    intro a ha
    by_contra hh
    exact ha (if_neg hh))

@[simp] theorem weightsOf_apply (P : Finset C) (n : ℕ) (x : C) :
    weightsOf P n x = if x∈P then n else 0 := rfl

theorem weightsOf_support_subset (P : Finset C) (n : ℕ) : (weightsOf P n).support ⊆ P := by
  intro x h
  by_contra hx
  exact Finsupp.mem_support_iff.mp h (by simp [hx])

theorem weightsOf_support (P : Finset C) {n : ℕ} (hn : n ≠ 0) :
    (weightsOf P n).support = P := by
  ext x
  by_cases h : x∈P <;> simp [Finsupp.mem_support_iff,h,hn]

def uniformLabel {compatible : C → C → Prop} (P : Finset C)
    (h : (P : Set C).Pairwise compatible) (n : ℕ) : Label compatible :=
  ⟨weightsOf P n,h.mono (weightsOf_support_subset P n)⟩

@[simp] theorem uniformLabel_val {compatible : C → C → Prop} (P : Finset C)
    (h : (P : Set C).Pairwise compatible) (n : ℕ) :
    (uniformLabel P h n).val = weightsOf P n := rfl

theorem uniformLabel_support {compatible : C → C → Prop} (P : Finset C)
    (h : (P : Set C).Pairwise compatible) {n : ℕ} (hn : n ≠ 0) :
    (uniformLabel P h n).val.support = P := weightsOf_support P hn

def FourPants {compatible : C → C → Prop} (x : Label compatible) : Prop :=
  Pants compatible x.val.support ∧ x.val = weightsOf x.val.support 4

theorem uniformFour {compatible : C → C → Prop} {P : Finset C}
    (h : Pants compatible P) : FourPants (uniformLabel P h.2.1 4) := by
  unfold FourPants
  rw [uniformLabel_support _ _ (by decide : (4 : ℕ) ≠ 0)]
  exact ⟨h,rfl⟩

theorem uniformTwo_not_four {compatible : C → C → Prop} {P : Finset C}
    (h : (P : Set C).Pairwise compatible) : ¬FourPants (uniformLabel P h 2) := by
  rintro ⟨hp,he⟩
  have hs := uniformLabel_support P h (by decide : (2:ℕ) ≠ 0)
  rw [hs] at hp he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [hp.1]; decide)
  have e := congrFun (congrArg DFunLike.coe he) i
  norm_num [hi] at e

variable {V : Type*} [CommRing V]

def traceMonomial {compatible : C → C → Prop} (t : C → V) (i : Label compatible) : V :=
  ∏ a ∈ i.val.support, (t a) ^ i.val a

theorem traceMonomial_uniform {compatible : C → C → Prop} (t : C → V) (P : Finset C)
    (h : (P : Set C).Pairwise compatible) {n : ℕ} (hn : n ≠ 0) :
    traceMonomial t (uniformLabel P h n) = ∏ p ∈ P,t p^n := by
  unfold traceMonomial
  rw [uniformLabel_support _ _ hn]
  apply Finset.prod_congr rfl
  intro a ha
  simp [ha]

end
end FGBasis
