import NT.Combinatorics.ComparableSorting.StrictBregman
import NT.Combinatorics.ComparableSorting.ChainComponents
import NT.Combinatorics.ComparableSorting.BalancedRigidity
import NT.Combinatorics.ComparableSorting.Relabel

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A I : Type*}
variable [Fintype A] [DecidableEq A] [PartialOrder A]
variable [Fintype I] [DecidableEq I]

private theorem line_sum (q : ℕ) :
    (∑ i : A, (logFactorialMean q+
        (((comparisonNeighbors i).card:ℝ)-(q:ℝ))*factorialSlope q)) =
      (Fintype.card A:ℝ)*logFactorialMean q+
        (((Fintype.card A:ℝ)+2*comparableCount A)-(Fintype.card A:ℝ)*q)*factorialSlope q := by
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum,sum_comparisonNeighbors]
  push_cast
  rfl

/-- Equality forces the cap to be met, an equivalence relation of
comparable points, and exactly the two possible chain lengths. -/
theorem equality_conditions_balanced (s : I→ℕ) (q : ℕ) (hq : 0<q)
    (hs : ∀ i, s i=q ∨ s i=q+1) (hsize : Fintype.card A=Fintype.card (Chains s))
    (hcomp : comparableCount A≤comparableCount (Chains s))
    (hext : extensionCount A=extensionCount (Chains s)) :
    comparableCount A=comparableCount (Chains s) ∧
    IsTrans A (Comparable (A:=A)) ∧
    ∀ x : A, (comparisonNeighbors x).card=q ∨ (comparisonNeighbors x).card=q+1 := by
  classical
  have hsort : Real.log ((Fintype.card A).factorial:ℝ) ≤
      Real.log (extensionCount A:ℝ)+Real.log ((comparableMatrix A).permanent:ℝ) := by
    have h := factorial_le_extensions_mul_permanent (A:=A)
    have hh : ((Fintype.card A).factorial:ℝ) ≤ (extensionCount A:ℝ)*((comparableMatrix A).permanent:ℝ) :=
      by exact_mod_cast h
    have he : (extensionCount A:ℝ)≠0 := by exact_mod_cast (extensionCount_pos (A:=A)).ne'
    have hp : ((comparableMatrix A).permanent:ℝ)≠0 :=
      by exact_mod_cast (comparisonPermanent_pos (A:=A)).ne'
    exact (Real.log_le_log (by positivity) hh).trans_eq (Real.log_mul he hp)
  have hper := comparisonPermanent_bregman (A:=A)
  have hmean := neighborMeans_support (A:=A) q hq
  have hchain := chain_means_eq_supported_line s q hs
  have hlog := chains_log_identity s
  have hchainMean : (∑ x : Chains s, logFactorialMean (comparisonNeighbors x).card) =
      ∑ i : I, logFactorialMean (s i)*(s i:ℝ) := by
    simp only [chain_neighbor_card,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp [nsmul_eq_mul,mul_comm]
  rw [← hchainMean,← hsize,← hext] at hlog
  rw [← hsize] at hchain
  have hcompReal : (comparableCount A:ℝ)≤comparableCount (Chains s) := by exact_mod_cast hcomp
  have hcompEq : comparableCount A=comparableCount (Chains s) := by
    by_contra hne
    have hlt : (comparableCount A:ℝ)<comparableCount (Chains s) :=
      lt_of_le_of_ne hcompReal (fun he => hne (by exact_mod_cast he))
    have he : 0<2*((comparableCount (Chains s):ℝ)-comparableCount A)*factorialSlope q :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) (factorialSlope_pos hq)
    linarith only [hsort,hper,hmean,hchain,hlog,he]
  rw [hcompEq] at hmean
  refine ⟨hcompEq,?_,?_⟩
  · refine ⟨?_⟩
    intro a b c hab hbc
    by_contra hac
    have hstrict := comparisonPermanent_bregman_strict hab hbc hac
    linarith only [hsort,hstrict,hmean,hchain,hlog]
  · intro x
    by_contra h
    push Not at h
    have hpos (i : A) : 0<(comparisonNeighbors i).card := by rw [comparisonNeighbors_card]; omega
    have hstrict : (∑ i : A, logFactorialMean (comparisonNeighbors i).card) <
        ∑ i : A, (logFactorialMean q+(((comparisonNeighbors i).card:ℝ)-(q:ℝ))*factorialSlope q) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact logFactorialMean_support_line (hpos i) hq
      · exact ⟨x,mem_univ _,logFactorialMean_support_line_strict (hpos x) hq h.1 h.2⟩
    rw [line_sum,hcompEq] at hstrict
    linarith only [hsort,hper,hstrict,hchain,hlog]

/-- Equality in the finite extremal comparison determines the entire
poset: it is isomorphic to the specified balanced union of chains. -/
theorem balanced_lengths_unique (s : I→ℕ) (q : ℕ) (hq : 0<q)
    (hs : ∀ i, s i=q ∨ s i=q+1) (hsize : Fintype.card A=Fintype.card (Chains s))
    (hcomp : comparableCount A≤comparableCount (Chains s))
    (hext : extensionCount A=extensionCount (Chains s)) :
    Nonempty (A ≃o Chains s) := by
  obtain ⟨hc,ht,hr⟩ := equality_conditions_balanced s q hq hs hsize hcomp hext
  let e := componentsOrderIso ht
  have hlength (i : CompIndex ht) : componentSize ht i=q ∨ componentSize ht i=q+1 := by
    let j : Fin (componentSize ht i) := ⟨0,componentSize_pos ht i⟩
    have he := neighbor_card_orderIso e (⟨i,j⟩ : Chains (componentSize ht))
    rw [chain_neighbor_card] at he
    rw [he]
    exact hr _
  have hsize' : Fintype.card (Chains (componentSize ht))=Fintype.card (Chains s) :=
    (Fintype.card_congr e.toEquiv).trans hsize
  have hcomp' : comparableCount (Chains (componentSize ht))=comparableCount (Chains s) :=
    (comparableCount_orderIso e).trans hc
  obtain ⟨e'⟩ := chains_rigidity _ s q hq hlength hs hsize' hcomp'
  exact ⟨e.symm.trans e'⟩

theorem balanced_minimizer_unique
    (k : ℕ) (hk : 2≤k) (hkn : k≤Fintype.card A)
    (hcomp : comparableCount A≤comparableCount (Chains (balancedLength (Fintype.card A) k))) :
    extensionCount A=extensionCount (Chains (balancedLength (Fintype.card A) k)) ↔
      Nonempty (A ≃o Chains (balancedLength (Fintype.card A) k)) := by
  constructor
  · intro he
    apply balanced_lengths_unique _ (Fintype.card A/k) _ _ _ hcomp he
    · exact Nat.div_pos hkn (by omega)
    · exact balancedLength_either _ _
    · exact (balancedTotal (Fintype.card A) k (by omega)).symm
  · rintro ⟨e⟩
    exact extensionCount_orderIso e

#print axioms equality_conditions_balanced
#print axioms balanced_minimizer_unique

end
end ComparableSorting
