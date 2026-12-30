import NT.NetworkScience.DeletionOrdering.RetentionConcentration

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Retention

variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq V]

/-- Fill the active population using the supplied flags and leave
every other flag at its deterministic value. -/
def liftFlags (e : A⊕B ≃ V) (outside : B→Bool) (a : A→Bool) : V→Bool :=
  fun v => Sum.elim a outside (e.symm v)

lemma liftFlags_inl (e : A⊕B ≃ V) (outside : B→Bool) (a : A→Bool) (v : A) :
    liftFlags e outside a (e (Sum.inl v)) = a v := by simp [liftFlags]

lemma liftFlags_inr (e : A⊕B ≃ V) (outside : B→Bool) (a : A→Bool) (v : B) :
    liftFlags e outside a (e (Sum.inr v)) = outside v := by simp [liftFlags]

def deterministicRate (outside : B→Bool) (v : B) : ℝ := if outside v then 1 else 0

lemma deterministic_weight (outside χ : B→Bool) :
    weight (deterministicRate outside) ∅ χ=if χ=outside then 1 else 0 := by
  by_cases h : χ=outside
  · rw [if_pos h,h]
    apply Finset.prod_eq_one
    intro v _
    cases hv : outside v <;> simp [factor,deterministicRate,hv]
  · rw [if_neg h]
    obtain ⟨v,hv⟩ : ∃ v, χ v≠outside v := by
      by_contra! hh
      exact h (funext hh)
    unfold weight
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    cases ho : outside v <;> cases hc : χ v <;> simp_all [factor,deterministicRate]

def splitFlags (e : A⊕B ≃ V) : (V→Bool) ≃ (A→Bool)×(B→Bool) :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow A B Bool)

lemma splitFlags_symm_apply (e : A⊕B ≃ V) (a : A→Bool) (b : B→Bool) :
    (splitFlags e).symm (a,b)=liftFlags e b a := rfl

lemma weight_liftFlags (e : A⊕B ≃ V) (s : V→ℝ) (p : ℝ) (outside : B→Bool)
    (ha : ∀ a, s (e (Sum.inl a))=p) (hb : ∀ b, s (e (Sum.inr b))=deterministicRate outside b)
    (a : A→Bool) (b : B→Bool) :
    weight s ∅ (liftFlags e b a) =
      weight (fun _ : A => p) ∅ a * weight (deterministicRate outside) ∅ b := by
  unfold weight
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp only [liftFlags_inl,liftFlags_inr,factor,Finset.notMem_empty,if_false,ha,hb]

/-- With deterministic flags outside a population, the full
independent product law reduces exactly to the Bernoulli law on
the active population. -/
theorem average_fixed_outside (e : A⊕B ≃ V) (s : V→ℝ) (p : ℝ) (outside : B→Bool)
    (ha : ∀ a, s (e (Sum.inl a))=p) (hb : ∀ b, s (e (Sum.inr b))=deterministicRate outside b)
    (f : (V→Bool)→ℝ) :
    average s ∅ f = average (fun _ : A => p) ∅ (fun χ => f (liftFlags e outside χ)) := by
  unfold average
  rw [← (splitFlags e).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [splitFlags_symm_apply,weight_liftFlags e s p outside ha hb,deterministic_weight]
  have he (b : B→Bool) :
      weight (fun _ : A => p) ∅ a*(if b=outside then 1 else 0)*f (liftFlags e b a) =
        if b=outside then weight (fun _ : A => p) ∅ a*f (liftFlags e b a) else 0 := by
    split_ifs <;> ring
  simp [he]

#print axioms average_fixed_outside

end Retention
end
end Newman
