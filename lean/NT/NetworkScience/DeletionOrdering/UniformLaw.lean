import NT.NetworkScience.DeletionOrdering.EmpiricalConcentration
import NT.NetworkScience.DeletionOrdering.InternalMatching

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace FiniteAverage

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

lemma fiber_sum (key : X→Y) (f : X→ℝ) :
    (∑ y : Y, ∑ x : {x // key x=y}, f x.1)=∑ x : X, f x := by
  have he := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset X)
    (Finset.univ : Finset Y) key f
  simp only [Finset.mem_univ,Finset.filter_true] at he
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun y _ =>
    (Finset.sum_subtype (Finset.univ.filter (fun x => key x=y))
      (fun x => by simp) f).symm

lemma mean_uniform_fibers [Nonempty X] [Nonempty Y] (key : X→Y)
    (hcount : ∀ y, Fintype.card {x // key x=y} * Fintype.card Y = Fintype.card X)
    (g : Y→ℝ) : mean (fun x => g (key x)) = mean g := by
  unfold mean
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2
  rw [← fiber_sum key (fun x => g (key x)),Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  have he : (∑ x : {x // key x=y}, g (key x.1))=∑ _x : {x // key x=y}, g y :=
    Finset.sum_congr rfl fun x _ => congrArg g x.2
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_right_comm]
  have hr : (Fintype.card {x // key x=y}:ℝ)*(Fintype.card Y:ℝ) = (Fintype.card X:ℝ) := by
    exact_mod_cast hcount y
  simpa only [mul_comm] using congrArg (fun r : ℝ => r*g y) hr

lemma mean_le_by_fibers (key : X→Y) (f : X→ℝ) (g : Y→ℝ)
    (h : ∀ y, Nonempty {x // key x=y} → mean (fun x : {x // key x=y} => f x.1) ≤ g y) :
    mean f ≤ mean (fun x => g (key x)) := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← fiber_sum key f,← fiber_sum key (fun x => g (key x))]
  apply Finset.sum_le_sum
  intro y _
  have he : (∑ x : {x // key x=y}, g (key x.1)) =
      (Fintype.card {x // key x=y}:ℝ)*g y := by
    have hp : (∑ x : {x // key x=y}, g (key x.1))=∑ _x : {x // key x=y}, g y :=
      Finset.sum_congr rfl fun x _ => congrArg g x.2
    rw [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [he,mul_comm]
  by_cases hh : Nonempty {x // key x=y}
  · letI := hh
    exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp (h y hh)
  · haveI : IsEmpty {x // key x=y} := not_nonempty_iff.mp hh
    simp

end FiniteAverage

namespace Match
namespace GivenInternal

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ} {i : I} {S : Finset A}

/-- Uniform expectation over the original fiber projects to uniform
expectation on the actual internal configuration. -/
theorem local_uniform_expectation [Nonempty (GivenInternal color M i S)] (f : Bare (↥S)→ℝ) :
    FiniteAverage.mean (fun p : GivenInternal color M i S => f p.localMatching) =
      FiniteAverage.mean f := by
  let p : GivenInternal color M i S := Classical.choice inferInstance
  letI : Nonempty (Bare (↥S)) := ⟨p.localMatching⟩
  exact FiniteAverage.mean_uniform_fibers localMatching local_uniform_count f

#print axioms local_uniform_expectation
#print axioms FiniteAverage.mean_le_by_fibers

end GivenInternal
end Match
end
end Newman
