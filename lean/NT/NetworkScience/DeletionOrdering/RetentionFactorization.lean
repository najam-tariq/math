import NT.NetworkScience.DeletionOrdering.RetentionConcentration

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Retention

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Other (v : V) := {x : V // x ≠ v}

def insertBit (v : V) (b : Bool) (x : Other v→Bool) : V→Bool :=
  fun i => if h : i=v then b else x ⟨i,h⟩

def bitSplit (v : V) : (V→Bool) ≃ Bool×(Other v→Bool) where
  toFun χ := (χ v, fun x => χ x.1)
  invFun f := insertBit v f.1 f.2
  left_inv χ := by
    funext i
    by_cases h : i=v <;> simp [insertBit,h]
  right_inv f := by
    apply Prod.ext
    · simp [insertBit]
    · funext i
      exact dif_neg i.2

lemma weight_insertBit (s : V→ℝ) (v : V) (b : Bool) (x : Other v→Bool) :
    weight s ∅ (insertBit v b x) =
      factor s ∅ v b * ∏ i : Other v, factor s ∅ i.1 (x i) := by
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  congr 1
  · simp [insertBit]
  · rw [Finset.prod_subtype (p := fun i => i≠v) _ (fun _ => by simp) _]
    apply Finset.prod_congr rfl
    intro i _
    rw [insertBit,dif_neg i.2]

/-- Factor an observable of one coin from an observable depending
only on all the other coins, in the actual finite product law. -/
theorem average_factor_bit (s : V→ℝ) (v : V) (f : (V→Bool)→ℝ) (g : Bool→ℝ)
    (hf : ∀ χ ψ, (∀ u, u≠v → χ u=ψ u) → f χ=f ψ) :
    average s ∅ (fun χ => f χ*g (χ v)) =
      average s ∅ f * (∑ b : Bool, factor s ∅ v b*g b) := by
  let w (x : Other v→Bool) := ∏ u : Other v, factor s ∅ u.1 (x u)
  let F (x : Other v→Bool) := f (insertBit v false x)
  have he (b : Bool) (x : Other v→Bool) : f (insertBit v b x)=F x := by
    apply hf
    intro u hu
    simp [insertBit,hu]
  have hl : (∑ χ, weight s ∅ χ*(f χ*g (χ v))) =
      ∑ b : Bool,∑ x : Other v→Bool, (factor s ∅ v b*g b)*(w x*F x) := by
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (bitSplit v)
    intro χ
    let z := bitSplit v χ
    have hz : insertBit v z.1 z.2=χ := (bitSplit v).symm_apply_apply χ
    have hw : weight s ∅ χ=factor s ∅ v z.1*w z.2 := hz ▸ weight_insertBit s v z.1 z.2
    have hF : f χ=F z.2 := hz ▸ he z.1 z.2
    change weight s ∅ χ*(f χ*g z.1)=(factor s ∅ v z.1*g z.1)*(w z.2*F z.2)
    rw [hw,hF]
    ring
  have hav : average s ∅ f = ∑ x : Other v→Bool, w x*F x := by
    have he' : (∑ χ, weight s ∅ χ*f χ) =
        ∑ b : Bool,∑ x : Other v→Bool, factor s ∅ v b*(w x*F x) := by
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_equiv (bitSplit v)
      intro χ
      let z := bitSplit v χ
      have hz : insertBit v z.1 z.2=χ := (bitSplit v).symm_apply_apply χ
      have hw : weight s ∅ χ=factor s ∅ v z.1*w z.2 := hz ▸ weight_insertBit s v z.1 z.2
      have hF : f χ=F z.2 := hz ▸ he z.1 z.2
      change weight s ∅ χ*f χ=factor s ∅ v z.1*(w z.2*F z.2)
      rw [hw,hF,mul_assoc]
    unfold average
    rw [he']
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,factor_sum,one_mul]
  unfold average at *
  rw [hl,hav]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,mul_comm]

/-- All moments of a single coin agree with its explicit two-point law. -/
lemma average_bit_test (s : V→ℝ) (v : V) (g : Bool→ℝ) :
    average s ∅ (fun χ => g (χ v))=∑ b : Bool,factor s ∅ v b*g b := by
  have h := average_factor_bit s v (fun _ => (1:ℝ)) g (fun _ _ _ => rfl)
  simpa only [one_mul,average_const] using h

#print axioms average_factor_bit

end Retention
end
end Newman
