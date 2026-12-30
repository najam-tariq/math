import NT.Combinatorics.ComparableSorting.ChainCounting
import NT.Combinatorics.ComparableSorting.ComparisonCounts
import Mathlib.Algebra.BigOperators.Intervals

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A I : Type*} [Fintype A] [DecidableEq A] [PartialOrder A] [Fintype I] [DecidableEq I]

theorem chain_neighbor_card (s : I→ℕ) (x : Chains s) :
    (comparisonNeighbors x).card=s x.1 := by
  classical
  obtain ⟨i,j⟩ := x
  let e : Fin (s i) ↪ Chains s :=
    ⟨fun t : Fin (s i) => (⟨i,t⟩ : Chains s),fun _ _ h => (Sigma.mk.inj_iff.mp h).2.eq⟩
  have he : comparisonNeighbors (⟨i,j⟩ : Chains s)=(univ : Finset (Fin (s i))).map e := by
    ext w
    obtain ⟨k,t⟩ := w
    by_cases h : i=k
    · subst k
      exact ⟨fun _ => Finset.mem_map.mpr ⟨t,mem_univ _,rfl⟩,fun _ =>
        Finset.mem_filter.mpr ⟨mem_univ _,(compare_chains_iff s _ _).mpr rfl⟩⟩
    · constructor
      · intro hm
        exact (h ((compare_chains_iff s _ _).mp (Finset.mem_filter.mp hm).2)).elim
      · intro hm
        obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hm
        exact (h (congrArg Sigma.fst hu)).elim
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem logMean_mul (k : ℕ) :
    (k:ℝ)*logFactorialMean k=Real.log (k.factorial:ℝ) := by
  by_cases hk : k=0
  · subst k
    simp [logFactorialMean]
  · have hn : (k:ℝ)≠0 := by exact_mod_cast hk
    unfold logFactorialMean
    field_simp

private theorem chains_sum_neighborMeans (s : I→ℕ) :
    (∑ x : Chains s, logFactorialMean (comparisonNeighbors x).card) =
      ∑ i : I, Real.log ((s i).factorial:ℝ) := by
  simp only [chain_neighbor_card,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,logMean_mul]

theorem chains_log_identity (s : I→ℕ) :
    Real.log ((Fintype.card (Chains s)).factorial:ℝ) =
      Real.log (extensionCount (Chains s):ℝ)+∑ i : I, logFactorialMean (s i) * (s i:ℝ) := by
  have hS (i : I) (_ : i∈(univ : Finset I)) : ((s i).factorial:ℝ)≠0 := by positivity
  have he : (extensionCount (Chains s):ℝ)≠0 := by
    exact_mod_cast (extensionCount_pos (A:=Chains s)).ne'
  have hp : ((∏ i, (s i).factorial : ℕ):ℝ)≠0 := by positivity
  have heq (i : I) (_ : i∈(univ : Finset I)) :
      logFactorialMean (s i)*(s i:ℝ)=Real.log ((s i).factorial:ℝ) := by
    rw [mul_comm,logMean_mul]
  rw [Finset.sum_congr rfl heq,← Real.log_prod hS,← Nat.cast_prod,← Real.log_mul he hp,
    ← Nat.cast_mul,chains_extension_count_mul]

theorem chain_means_eq_supported_line (s : I→ℕ) (q : ℕ)
    (hs : ∀ i, s i=q ∨ s i=q+1) :
    (∑ x : Chains s, logFactorialMean (comparisonNeighbors x).card) =
      (Fintype.card (Chains s):ℝ)*logFactorialMean q+
      (((Fintype.card (Chains s):ℝ)+2*comparableCount (Chains s))-
        (Fintype.card (Chains s):ℝ)*q)*factorialSlope q := by
  have hp (x : Chains s) (_ : x∈(univ : Finset (Chains s))) :
      logFactorialMean (comparisonNeighbors x).card =
        logFactorialMean q+(((comparisonNeighbors x).card:ℝ)-(q:ℝ))*factorialSlope q := by
    rw [chain_neighbor_card]
    rcases hs x.1 with h | h
    · simp [h]
    · rw [h,Nat.cast_succ]
      unfold factorialSlope
      ring
  rw [Finset.sum_congr rfl hp,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← Nat.cast_sum,sum_comparisonNeighbors]
  push_cast
  rfl

theorem balanced_lengths_minimize (s : I→ℕ) (q : ℕ) (hq : 0<q)
    (hs : ∀ i, s i=q ∨ s i=q+1) (hc : Fintype.card A=Fintype.card (Chains s))
    (hcomp : comparableCount A≤comparableCount (Chains s)) :
    extensionCount (Chains s)≤extensionCount A := by
  have h₁ := log_factorial_le_log_extensions_plus_neighborMeans (A:=A)
  have h₂ := neighborMeans_support (A:=A) q hq
  have h₃ := chain_means_eq_supported_line s q hs
  have h₄ := chains_log_identity s
  have hcomp' : (comparableCount A:ℝ)≤comparableCount (Chains s) := by exact_mod_cast hcomp
  have hgap : ((2:ℝ)*((comparableCount (Chains s):ℝ)-comparableCount A))*factorialSlope q≥0 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hcomp')) (factorialSlope_nonneg hq)
  have hchainMean : (∑ x : Chains s, logFactorialMean (comparisonNeighbors x).card) =
      ∑ i : I, logFactorialMean (s i)*(s i:ℝ) := by
    simp only [chain_neighbor_card,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp [nsmul_eq_mul,mul_comm]
  rw [← hchainMean] at h₄
  rw [hc] at h₁ h₂
  have hlog : Real.log (extensionCount (Chains s):ℝ) ≤ Real.log (extensionCount A:ℝ) := by
    linarith only [h₁,h₂,h₃,h₄,hgap]
  have hpB : 0 < (extensionCount (Chains s):ℝ) := by exact_mod_cast (extensionCount_pos (A:=Chains s))
  have hpA : 0 < (extensionCount A:ℝ) := by exact_mod_cast (extensionCount_pos (A:=A))
  exact_mod_cast (Real.log_le_log_iff hpB hpA).mp hlog

/-- The canonical balanced chains, in nondecreasing size order. -/
def balancedLength (n k : ℕ) (i : Fin k) : ℕ :=
  n/k+(if k-n%k ≤ i.val then 1 else 0)

theorem balancedLength_either (n k : ℕ) (i : Fin k) :
    balancedLength n k i=n/k ∨ balancedLength n k i=n/k+1 := by
  unfold balancedLength
  split <;> simp

theorem balancedTotal (n k : ℕ) (hk : 0<k) :
    Fintype.card (Chains (balancedLength n k))=n := by
  rw [Fintype.card_sigma]
  change (∑ i : Fin k, Fintype.card (Fin (balancedLength n k i)))=n
  have hf (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) := Fintype.card_fin (balancedLength n k i)
  rw [Finset.sum_congr rfl hf]
  simp only [balancedLength,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Finset.sum_boole]
  have he : ((univ : Finset (Fin k)).filter fun i => k-n%k ≤ i.val).card=n%k := by
    have hmap : ((univ : Finset (Fin k)).filter fun i => k-n%k ≤ i.val).map
        Fin.valEmbedding=Ico (k-n%k) k := by
      ext x
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨i,hi,he⟩
        rw [← he]
        exact ⟨hi,i.isLt⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨x,h₂⟩,h₁,rfl⟩
    rw [← Finset.card_map Fin.valEmbedding,hmap,Nat.card_Ico]
    have hn := Nat.mod_lt n hk
    omega
  rw [he]
  simpa [Nat.mul_comm] using Nat.div_add_mod n k

/-- Part (b) of Conjecture 13 of McDiarmid, Penman and Iliopoulos:
the balanced k-chain union has the fewest extensions under its
comparable-pair cap. -/
theorem conjecture13_balanced (k : ℕ) (hk : 2≤k) (hkn : k≤Fintype.card A)
    (hcomp : comparableCount A ≤ comparableCount (Chains (balancedLength (Fintype.card A) k))) :
    extensionCount (Chains (balancedLength (Fintype.card A) k))≤extensionCount A := by
  apply balanced_lengths_minimize _ (Fintype.card A/k)
  · exact Nat.div_pos hkn (by omega)
  · exact balancedLength_either _ _
  · exact (balancedTotal (Fintype.card A) k (by omega)).symm
  · exact hcomp

#print axioms balanced_lengths_minimize
#print axioms conjecture13_balanced

end
end ComparableSorting
