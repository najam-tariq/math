import Mathlib

namespace FGTrace

open scoped Pointwise
open Finset

abbrev Exponent (I : Type*) := I → ℤ
abbrev Laurent (I : Type*) := AddMonoidAlgebra ℤ (Exponent I)
abbrev Parity (I : Type*) := I → ZMod 2

variable {I : Type*}

def parity (e : Exponent I) : Parity I := fun i => (e i : ZMod 2)

@[simp] theorem parity_zero : parity (0 : Exponent I) = 0 := by
  funext i
  simp [parity]

@[simp] theorem parity_add (a b : Exponent I) : parity (a + b) = parity a + parity b := by
  funext i
  simp [parity]

theorem parity_self_add (p : Parity I) : p + p = 0 := by
  funext i
  have h : (2 : ZMod 2) = 0 := by decide
  change p i + p i = 0
  rw [← two_mul, h, zero_mul]

@[simp] theorem parity_neg (e : Exponent I) : parity (-e) = parity e := by
  have h : parity e + parity (-e) = 0 := by rw [← parity_add, add_neg_cancel, parity_zero]
  have h' : parity e + parity e = 0 := parity_self_add _
  exact add_left_cancel (h.trans h'.symm)

def Positive (f : Laurent I) : Prop := ∀ e, 0 ≤ f e

def Homogeneous (p : Parity I) (f : Laurent I) : Prop := ∀ e, f e ≠ 0 → parity e = p

theorem positive_single (e : Exponent I) {k : ℤ} (hk : 0 ≤ k) :
    Positive (AddMonoidAlgebra.single e k) := by
  classical
  intro a
  rw [AddMonoidAlgebra.single_apply]
  split <;> simp_all

theorem homogeneous_single (e : Exponent I) (k : ℤ) :
    Homogeneous (parity e) (AddMonoidAlgebra.single e k) := by
  classical
  intro a ha
  rw [AddMonoidAlgebra.single_apply] at ha
  by_cases h : e = a <;> simp_all

theorem positive_zero : Positive (0 : Laurent I) := fun _ => le_rfl
theorem homogeneous_zero (p : Parity I) : Homogeneous p 0 := by
  intro e h
  exact (h rfl).elim

theorem positive_one : Positive (1 : Laurent I) := by
  rw [AddMonoidAlgebra.one_def]
  exact positive_single _ (by decide)

theorem homogeneous_one : Homogeneous (0 : Parity I) (1 : Laurent I) := by
  rw [AddMonoidAlgebra.one_def, ← parity_zero]
  exact homogeneous_single _ _

theorem positive_add {f g : Laurent I} (hf : Positive f) (hg : Positive g) :
    Positive (f + g) := by
  intro e
  exact add_nonneg (hf e) (hg e)

theorem homogeneous_add {f g : Laurent I} {p : Parity I}
    (hf : Homogeneous p f) (hg : Homogeneous p g) : Homogeneous p (f + g) := by
  intro e h
  by_cases h₁ : f e = 0
  · apply hg
    intro h₂
    exact h (show f e + g e = 0 by rw [h₁, h₂, zero_add])
  · exact hf e h₁

theorem positive_mul {f g : Laurent I} (hf : Positive f) (hg : Positive g) :
    Positive (f * g) := by
  classical
  intro e
  rw [AddMonoidAlgebra.mul_apply]
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  change 0 ≤ (if a + b = e then f a * g b else 0)
  split
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

theorem homogeneous_mul {f g : Laurent I} {p q : Parity I}
    (hf : Homogeneous p f) (hg : Homogeneous q g) : Homogeneous (p + q) (f * g) := by
  classical
  intro e he
  have h := AddMonoidAlgebra.support_mul f g (Finsupp.mem_support_iff.mpr he)
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp h
  rw [parity_add, hf a (Finsupp.mem_support_iff.mp ha), hg b (Finsupp.mem_support_iff.mp hb)]

/-- Pullback along Xᵢ = Tᵢ² in the Laurent ring with formal T variables. -/
def doubleExponent : Exponent I →+ Exponent I where
  toFun a := fun i => 2 * a i
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp [mul_add]

theorem double_injective : Function.Injective (doubleExponent (I := I)) := by
  intro a b h
  funext i
  have hh := congrFun h i
  change 2 * a i = 2 * b i at hh
  omega

noncomputable def doubleLaurent : Laurent I →+* Laurent I :=
  AddMonoidAlgebra.mapDomainRingHom ℤ doubleExponent

theorem even_exponent {e : Exponent I} (he : parity e = 0) :
    e ∈ Set.range (doubleExponent (I := I)) := by
  classical
  have h i : ∃ k : ℤ, e i = 2 * k := by
    have hc : (e i : ZMod 2) = 0 := congrFun he i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hc
  choose f hf using h
  exact ⟨f,funext fun i => (hf i).symm⟩

theorem descend {f : Laurent I} (hf : Positive f) (h : Homogeneous 0 f) :
    ∃ q : Laurent I, Positive q ∧ doubleLaurent q = f := by
  let q := AddMonoidAlgebra.comapDomain doubleExponent double_injective f
  refine ⟨q,fun e => ?_,?_⟩
  · exact hf (doubleExponent e)
  · change AddMonoidAlgebra.mapDomain doubleExponent q = f
    apply AddMonoidAlgebra.mapDomain_comapDomain _ double_injective
    intro e he
    exact even_exponent (h e (Finsupp.mem_support_iff.mp he))

/-- Specialization at Tᵢ = 1 for all variables. -/
noncomputable def atOnes : Laurent I →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) 1 (fun _ _ => Commute.all _ _)

@[simp] theorem atOnes_single (e : Exponent I) (k : ℤ) :
    atOnes (AddMonoidAlgebra.single e k) = k := by simp [atOnes]

#print axioms descend

end FGTrace
