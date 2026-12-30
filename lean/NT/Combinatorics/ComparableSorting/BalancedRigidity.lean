import NT.Combinatorics.ComparableSorting.BalancedComparison
import Mathlib.Logic.Equiv.Set

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem chains_size_sum (s : I→ℕ) :
    Fintype.card (Chains s)=∑ i, s i := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Fintype.card_fin (s i)

theorem chains_size_square_sum (s : I→ℕ) :
    (∑ i, (s i)^2) = Fintype.card (Chains s)+2*comparableCount (Chains s) := by
  rw [← sum_comparisonNeighbors]
  simp only [chain_neighbor_card,Fintype.sum_sigma,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

private theorem sizes_rigidity_identity (s : I→ℕ) (q : ℕ) (h : ∀ i, s i=q ∨ s i=q+1) :
    (∑ i, (s i)^2) + q*(q+1)*Fintype.card I = (2*q+1)*(∑ i, s i) := by
  calc
    _ = ∑ i, ((s i)^2+q*(q+1)) := by
      simp [Finset.sum_add_distrib,nsmul_eq_mul,mul_comm]
    _ = ∑ i, (2*q+1)*s i := by
      apply Finset.sum_congr rfl
      intro i _
      rcases h i with h' | h' <;> rw [h'] <;> ring
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem sizes_sum_long (s : I→ℕ) (q : ℕ) (h : ∀ i, s i=q ∨ s i=q+1) :
    (∑ i, s i)=Fintype.card I*q+Fintype.card {i : I // s i=q+1} := by
  have he (i : I) (_ : i ∈ (univ : Finset I)) :
      s i=q+(if s i=q+1 then 1 else 0) := by
    rcases h i with h' | h'
    · simp [h']
    · simp [h']
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_boole,Fintype.card_subtype]
  rfl

/-- Isomorphism of disjoint chain orders under a size-preserving
bijection of the chain labels. -/
def chainsCongr (s : I→ℕ) (t : J→ℕ) (e : I ≃ J) (h : ∀ i, s i=t (e i)) :
    Chains s ≃o Chains t where
  toEquiv := Equiv.sigmaCongr e (fun i => finCongr (h i))
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change ((⟨e i,finCongr (h i) x⟩ : Chains t) ≤ ⟨e j,finCongr (h j) y⟩) ↔
      ((⟨i,x⟩ : Chains s) ≤ ⟨j,y⟩)
    by_cases he : i=j
    · subst j
      simp only [Sigma.mk_le_mk_iff]
      rfl
    · have hne : e i≠e j := fun hh => he (e.injective hh)
      constructor
      · intro hx
        exact (hne ((Sigma.le_def.mp hx).choose)).elim
      · intro hx
        exact (he ((Sigma.le_def.mp hx).choose)).elim

/-- The point count and comparable-pair count determine the chain
multiplicities once all lengths are two consecutive positive integers. -/
theorem chains_rigidity (s : I→ℕ) (t : J→ℕ) (q : ℕ) (hq : 0<q)
    (hs : ∀ i, s i=q ∨ s i=q+1) (ht : ∀ j, t j=q ∨ t j=q+1)
    (hsize : Fintype.card (Chains s)=Fintype.card (Chains t))
    (hpair : comparableCount (Chains s)=comparableCount (Chains t)) :
    Nonempty (Chains s ≃o Chains t) := by
  classical
  have hs₀ : (∑ i, s i)=∑ j, t j := by rwa [← chains_size_sum,← chains_size_sum]
  have hs₂ : (∑ i, (s i)^2)=∑ j, (t j)^2 := by rw [chains_size_square_sum,chains_size_square_sum,hsize,hpair]
  have hI := sizes_rigidity_identity s q hs
  have hJ := sizes_rigidity_identity t q ht
  rw [hs₀,hs₂] at hI
  have he : q*(q+1)*Fintype.card I=q*(q+1)*Fintype.card J :=
    Nat.add_left_cancel (hI.trans hJ.symm)
  have hc : Fintype.card I=Fintype.card J := Nat.eq_of_mul_eq_mul_left (by positivity) he
  let L : Set I := {i | s i=q+1}
  let R : Set J := {j | t j=q+1}
  have hlong : Fintype.card L=Fintype.card R := by
    rw [sizes_sum_long s q hs,sizes_sum_long t q ht,hc] at hs₀
    exact Nat.add_left_cancel hs₀
  have hshort : Fintype.card (Lᶜ : Set I)=Fintype.card (Rᶜ : Set J) := by
    change Fintype.card {i : I // ¬i∈L}=Fintype.card {j : J // ¬j∈R}
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc,hlong]
  let eL := Fintype.equivOfCardEq hlong
  let eS := Fintype.equivOfCardEq hshort
  let e : I≃J := (Equiv.Set.sumCompl L).symm.trans
    ((Equiv.sumCongr eL eS).trans (Equiv.Set.sumCompl R))
  refine ⟨chainsCongr s t e ?_⟩
  intro i
  by_cases hi : i∈L
  · have h₁ : s i=q+1 := hi
    have h₂ : t (eL ⟨i,hi⟩).val=q+1 := (eL ⟨i,hi⟩).property
    change s i=t ((Equiv.Set.sumCompl R)
      (Equiv.sumCongr eL eS ((Equiv.Set.sumCompl L).symm i)))
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hi]
    exact h₁.trans h₂.symm
  · have h₁ : s i=q := (hs i).resolve_right hi
    have h₂ : t (eS ⟨i,hi⟩).val=q :=
      (ht _).resolve_right (eS ⟨i,hi⟩).property
    change s i=t ((Equiv.Set.sumCompl R)
      (Equiv.sumCongr eL eS ((Equiv.Set.sumCompl L).symm i)))
    rw [Equiv.Set.sumCompl_symm_apply_of_notMem hi]
    exact h₁.trans h₂.symm

#print axioms chains_rigidity

end
end ComparableSorting
