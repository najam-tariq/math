import Mathlib

open Finset Fintype
open scoped BigOperators

namespace Newman
noncomputable section

namespace Exposure

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A finite exposure history is a table of known images. The proofs do
not assume it is consistent unless a compatible permutation exists. -/
def Compatible (history : Finset (A×A)) (σ : Equiv.Perm A) : Prop :=
  ∀ p∈history, σ p.1=p.2

def Fresh (history : Finset (A×A)) (a : A) : Prop :=
  ∀ p∈history, a≠p.1

def Available (history : Finset (A×A)) (b : A) : Prop :=
  ∀ p∈history, b≠p.2

local instance (h : Finset (A×A)) :
    DecidablePred (Compatible h) := fun _ => by unfold Compatible; infer_instance
local instance (h : Finset (A×A)) :
    DecidablePred (Available h) := fun _ => by unfold Available; infer_instance

lemma compatible_fresh_image {history : Finset (A×A)} {a : A} (ha : Fresh history a)
    {σ : Equiv.Perm A} (hσ : Compatible history σ) :
    Available history (σ a) := by
  intro p hp he
  exact ha p hp (σ.injective (he.trans (hσ p hp).symm))

def AvailableValue (history : Finset (A×A)) := {b : A // Available history b}
def Completion (history : Finset (A×A)) := {σ : Equiv.Perm A // Compatible history σ}

instance (history : Finset (A×A)) : Fintype (AvailableValue history) :=
  inferInstanceAs (Fintype {b : A // Available history b})
instance (history : Finset (A×A)) : Fintype (Completion history) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm A // Compatible history σ})

instance (history : Finset (A×A)) : DecidableEq (AvailableValue history) :=
  inferInstanceAs (DecidableEq {b : A // Available history b})

def nextImage (history : Finset (A×A)) (a : A) (ha : Fresh history a) :
    Completion history → AvailableValue history :=
  fun σ => ⟨σ.1 a,compatible_fresh_image ha σ.2⟩

lemma swap_preserves (history : Finset (A×A)) (b c : AvailableValue history)
    (σ : Completion history) :
    Compatible history (σ.1.trans (Equiv.swap b.1 c.1)) := by
  intro p hp
  change Equiv.swap b.1 c.1 (σ.1 p.1) = p.2
  rw [σ.2 p hp]
  exact Equiv.swap_apply_of_ne_of_ne (b.2 p hp).symm (c.2 p hp).symm

/-- Given the same revealed history, swap two unused images to biject
the completions for any two values of the next fresh image. -/
def swapFibers (history : Finset (A×A)) (a : A) (ha : Fresh history a)
    (b c : AvailableValue history) :
    {σ // nextImage history a ha σ=b} ≃ {σ // nextImage history a ha σ=c} where
  toFun σ :=
    ⟨⟨σ.1.1.trans (Equiv.swap b.1 c.1),swap_preserves history b c σ.1⟩,by
      apply Subtype.ext
      have hb : σ.1.1 a=b.1 := congrArg Subtype.val σ.2
      change Equiv.swap b.1 c.1 (σ.1.1 a)=c.1
      rw [hb,Equiv.swap_apply_left]⟩
  invFun σ :=
    ⟨⟨σ.1.1.trans (Equiv.swap b.1 c.1),swap_preserves history b c σ.1⟩,by
      apply Subtype.ext
      have hc : σ.1.1 a=c.1 := congrArg Subtype.val σ.2
      change Equiv.swap b.1 c.1 (σ.1.1 a)=b.1
      rw [hc,Equiv.swap_apply_right]⟩
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    exact Equiv.swap_apply_self _ _ _
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    exact Equiv.swap_apply_self _ _ _

/-- Conditional on any feasible partial exposure, the next image is
exactly uniform on unused values, expressed without division by an
empty space of completions. -/
theorem uniform_fresh_image_count (history : Finset (A×A)) (a : A)
    (ha : Fresh history a) (b : AvailableValue history) :
    Fintype.card {σ // nextImage history a ha σ=b} * Fintype.card (AvailableValue history) =
      Fintype.card (Completion history) := by
  have h (j : AvailableValue history) :
      Fintype.card {σ // nextImage history a ha σ=j} =
      Fintype.card {σ // nextImage history a ha σ=b} :=
    Fintype.card_congr (swapFibers history a ha j b)
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (nextImage history a ha))
  rw [Fintype.card_sigma] at he
  rw [← he]
  simp only [h,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,mul_comm]

theorem uniform_fresh_image_probability (history : Finset (A×A)) (a : A)
    (ha : Fresh history a) (b : AvailableValue history) [Nonempty (Completion history)] :
    (Fintype.card {σ // nextImage history a ha σ=b}:ℝ)/Fintype.card (Completion history) =
      (1:ℝ)/Fintype.card (AvailableValue history) := by
  have hb : 0 < (Fintype.card (AvailableValue history):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)
  have hc : 0 < (Fintype.card (Completion history):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_div_iff hc.ne' hb.ne').2
  rw [one_mul]
  exact_mod_cast uniform_fresh_image_count history a ha b

/-- Summing the equal fresh-image fibers gives the exact probability
for any category of available pool labels. Unlike an independent
draw, the denominator counts only labels not yet revealed. -/
theorem uniform_fresh_category (history : Finset (A×A)) (a : A) (ha : Fresh history a)
    (good : AvailableValue history→Prop) [DecidablePred good]
    [Nonempty (Completion history)] :
    (Fintype.card {σ : Completion history // good (nextImage history a ha σ)}:ℝ) /
      Fintype.card (Completion history) =
    (Fintype.card {b : AvailableValue history // good b}:ℝ) / Fintype.card (AvailableValue history) := by
  let C := {σ : Completion history // good (nextImage history a ha σ)}
  let B := {b : AvailableValue history // good b}
  let f (σ : C) : B := ⟨nextImage history a ha σ.1,σ.2⟩
  have he (b : B) : {σ : C // f σ = b} ≃ {σ // nextImage history a ha σ=b.1} :=
    { toFun := fun σ => ⟨σ.1.1,congrArg Subtype.val σ.2⟩
      invFun := fun σ => ⟨⟨σ.1,σ.2.symm ▸ b.2⟩,Subtype.ext σ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Completion history))
  have hb : 0 < (Fintype.card (AvailableValue history):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨nextImage history a ha σ⟩)
  have hc : 0 < (Fintype.card (Completion history):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_eq_div_iff hc.ne' hb.ne').2
  have hCard : Fintype.card C * Fintype.card (AvailableValue history) =
      Fintype.card B * Fintype.card (Completion history) := by
    have hSum := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Fintype.card_sigma] at hSum
    rw [← hSum,Finset.sum_mul]
    simp only [fun b : B => Fintype.card_congr (he b),uniform_fresh_image_count history a ha,
      Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ]
  exact_mod_cast hCard

#print axioms uniform_fresh_category
#print axioms uniform_fresh_image_probability

end Exposure
end
end Newman
