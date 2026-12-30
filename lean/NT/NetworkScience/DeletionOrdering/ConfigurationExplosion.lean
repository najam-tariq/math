import NT.NetworkScience.DeletionOrdering.OneTypeStep
import NT.NetworkScience.DeletionOrdering.Retention

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V]

/-- A deleted vertex is replaced by one private degree-one leaf per
stub. No pair is resampled, redirected or removed at this stage. -/
def explodeOwner (owner : A→V) (live : V→Bool) (a : A) : V⊕A :=
  if live (owner a) then Sum.inl (owner a) else Sum.inr a

lemma in_ownerStubs {X Y : Type*} [Fintype X] (owner : X→Y) (a : X) (v : Y) :
    a∈ownerStubs owner v ↔ owner a=v := by simp [ownerStubs]

lemma explode_left_degree (owner : A→V) (live : V→Bool) (v : V) :
    degree (explodeOwner owner live) (Sum.inl v) = if live v then degree owner v else 0 := by
  unfold degree
  by_cases hv : live v
  · have hh : ownerStubs (explodeOwner owner live) (Sum.inl v)=ownerStubs owner v := by
      ext a
      simp only [ownerStubs,mem_filter,mem_univ,true_and,explodeOwner]
      by_cases ha : live (owner a)
      · simp [ha]
      · simp only [ha,if_false,reduceCtorEq,false_iff]
        intro he
        exact ha (he.symm ▸ hv)
    rw [hh,if_pos hv]
  · have hh : ownerStubs (explodeOwner owner live) (Sum.inl v)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have he : explodeOwner owner live a=Sum.inl v := (in_ownerStubs _ _ _).mp ha
      unfold explodeOwner at he
      by_cases hh : live (owner a)
      · rw [if_pos hh] at he
        exact hv (Sum.inl.inj he ▸ hh)
      · rw [if_neg hh] at he
        exact nomatch he
    simp only [hh,if_neg hv,Finset.card_empty]

lemma explode_right_degree (owner : A→V) (live : V→Bool) (a : A) :
    degree (explodeOwner owner live) (Sum.inr a) = if live (owner a) then 0 else 1 := by
  unfold degree
  by_cases ha : live (owner a)
  · have hh : ownerStubs (explodeOwner owner live) (Sum.inr a)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have he : explodeOwner owner live b=Sum.inr a := (in_ownerStubs _ _ _).mp hb
      unfold explodeOwner at he
      by_cases hh : live (owner b)
      · rw [if_pos hh] at he
        exact nomatch he
      · rw [if_neg hh] at he
        exact hh ((Sum.inr.inj he).symm ▸ ha)
    simp only [hh,if_pos ha,Finset.card_empty]
  · have hh : ownerStubs (explodeOwner owner live) (Sum.inr a)={a} := by
      ext b
      simp only [ownerStubs,mem_filter,mem_univ,true_and,explodeOwner,Finset.mem_singleton]
      by_cases hb : live (owner b)
      · simp only [hb,if_true,reduceCtorEq,false_iff]
        intro he
        exact ha (he ▸ hb)
      · simp [hb]
    rw [hh,if_neg ha,Finset.card_singleton]

lemma explode_degree_cap (owner : A→V) (live : V→Bool) (D : ℕ)
    (hD₁ : 1 ≤ D) (hD : ∀ v, degree owner v ≤ D) :
    ∀ u, degree (explodeOwner owner live) u ≤ D := by
  rintro (v | a)
  · rw [explode_left_degree]
    split_ifs
    · exact hD v
    · exact Nat.zero_le _
  · rw [explode_right_degree]
    split_ifs
    · exact Nat.zero_le _
    · exact hD₁

lemma explode_degree_at_stub (owner : A→V) (live : V→Bool) (a : A) :
    degree (explodeOwner owner live) (explodeOwner owner live a) =
      if live (owner a) then degree owner (owner a) else 1 := by
  by_cases ha : live (owner a)
  · simp [explodeOwner,ha,explode_left_degree]
  · simp [explodeOwner,ha,explode_right_degree]

lemma sum_by_owner (owner : A→V) (f : V→ℝ) :
    (∑ a : A, f (owner a)) = ∑ v : V, (degree owner v:ℝ)*f v := by
  have he := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset A)
    (Finset.univ : Finset V) owner (fun a => f (owner a))
  simp only [Finset.mem_univ,Finset.filter_true] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro v _
  have hh : (∑ a∈ownerStubs owner v, f (owner a))=∑ _a∈ownerStubs owner v, f v := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  change (∑ a∈ownerStubs owner v, f (owner a))=_
  rw [hh,Finset.sum_const,nsmul_eq_mul]
  rfl

def explodedExcess (owner : A→V) (live : V→Bool) : ℝ :=
  (∑ a : A, (degree (explodeOwner owner live) (explodeOwner owner live a):ℝ)) -
    2*(Fintype.card A:ℝ)

/-- Splitting deleted vertices as leaves gives a sample score of
Σ_v (live(v) d_v(d_v-1)-d_v), exactly preserving the stub total. -/
theorem explodedExcess_eq (owner : A→V) (live : V→Bool) :
    explodedExcess owner live =
      ∑ v : V, (if live v then (degree owner v:ℝ)*((degree owner v:ℝ)-1) else 0) -
        (Fintype.card A:ℝ) := by
  unfold explodedExcess
  have hcard : (∑ v : V,(degree owner v:ℝ))=(Fintype.card A:ℝ) := by
    have h := sum_by_owner owner (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at h
    exact h.symm
  simp_rw [explode_degree_at_stub,Nat.cast_ite,Nat.cast_one]
  rw [sum_by_owner owner (fun v => if live v then (degree owner v:ℝ) else 1)]
  have he : (∑ v : V, (degree owner v:ℝ)*(if live v then (degree owner v:ℝ) else 1)) =
      (∑ v : V, if live v then (degree owner v:ℝ)*((degree owner v:ℝ)-1) else 0) +
        (Fintype.card A:ℝ) := by
    rw [← hcard,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [he]
  ring

/-- Averaging the exploded score over the independent site flags gives
the exact usual site-retention excess-degree criterion. -/
theorem mean_explodedExcess (owner : A→V) (s : V→ℝ) :
    (∑ live : V→Bool, Retention.weight s ∅ live*explodedExcess owner live)=
      ∑ v : V, (s v*(degree owner v:ℝ)*((degree owner v:ℝ)-1)-(degree owner v:ℝ)) := by
  let K : ℝ := Fintype.card A
  let u (v : V) (live : V→Bool) : ℝ :=
    if live v then (degree owner v:ℝ)*((degree owner v:ℝ)-1) else 0
  let w (live : V→Bool) := Retention.weight s ∅ live
  have he (v : V) : (∑ live : V→Bool, w live*u v live) =
      s v*((degree owner v:ℝ)*((degree owner v:ℝ)-1)) := by
    unfold w u
    rw [Retention.expectation_fresh_coin s ∅ (Finset.notMem_empty v)
      (fun _ => (degree owner v:ℝ)*((degree owner v:ℝ)-1)),
      ← Finset.sum_mul,Retention.weight_sum,one_mul]
  have hcard : K=∑ v : V,(degree owner v:ℝ) := by
    have h := sum_by_owner owner (fun _ => 1)
    simpa only [K,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] using h
  simp only [explodedExcess_eq]
  change (∑ live : V→Bool, w live*((∑ v, u v live)-K)) = _
  rw [show (∑ live : V→Bool, w live*((∑ v, u v live)-K)) =
      (∑ live : V→Bool, ∑ v, w live*u v live)-(∑ live : V→Bool, w live*K) by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]]
  rw [Finset.sum_comm,← Finset.sum_mul]
  simp only [he,w,Retention.weight_sum,one_mul]
  rw [hcard,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun v _ => by ring)

#print axioms explodedExcess_eq
#print axioms mean_explodedExcess

end OneType
end
end Newman
