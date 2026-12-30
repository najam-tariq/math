import NT.NetworkScience.DeletionOrdering.Tables

open Finset
open scoped BigOperators

namespace Newman
noncomputable section

namespace Pairing

abbrev Counts := Type3 → Type3 → ℕ

def vertices (n : ℕ) (i : Type3) : ℕ := n * (![120000,55000,3000] i)
abbrev Stub (n : ℕ) := Σ i : Type3, Fin (vertices n i) × Fin (degree i)

def poolCounts (plus : Bool) (n : ℕ) : Counts :=
  if plus then fun i j => 6*n*plusNumerator i j
  else fun i j => 300*n*minusNumerator i j

abbrev Pool (M : Counts) := Σ i : Type3, Σ j : Type3, Fin (M i j)

lemma pool_symmetric (plus : Bool) (n : ℕ) (i j : Type3) :
    poolCounts plus n i j = poolCounts plus n j i := by
  cases plus <;> fin_cases i <;> fin_cases j <;> rfl

lemma pool_even (plus : Bool) (n : ℕ) (i : Type3) : (poolCounts plus n i i)%2=0 := by
  cases plus
  · change (300*n*_)%2=0
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨150*n*minusNumerator i i,by ring⟩
  · change (6*n*_)%2=0
    exact Nat.dvd_iff_mod_eq_zero.mp ⟨3*n*plusNumerator i i,by ring⟩

lemma pool_row (plus : Bool) (n : ℕ) (i : Type3) :
    (∑ j, poolCounts plus n i j) = vertices n i * degree i := by
  cases plus <;> fin_cases i <;>
    norm_num [poolCounts,Fin.sum_univ_three,vertices,degree,excess,plusNumerator,minusNumerator,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

lemma pool_total (plus : Bool) (n : ℕ) :
    (∑ i, ∑ j, poolCounts plus n i j) = 300000*n := by
  simp only [pool_row]
  simp only [Fin.sum_univ_three,vertices,degree,excess,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
  ring

lemma pool_ratio (plus : Bool) {n : ℕ} (hn : n≠0) (i j : Type3) :
    (poolCounts plus n i j:ℝ)/((300000*n:ℕ):ℝ) =
      (if plus then assortative else disassortative) i j := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn
  cases plus <;>
    simp only [poolCounts,Bool.false_eq_true,if_false,if_true,assortative,disassortative,
      Nat.cast_mul,Nat.cast_ofNat] <;> field_simp <;> ring

lemma pool_vertex_ratio {n : ℕ} (hn : n≠0) (i : Type3) :
    (vertices n i:ℝ)/((178000*n:ℕ):ℝ) = vertex i := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn
  fin_cases i <;> norm_num [vertices,vertex,Nat.cast_mul] <;> field_simp <;> ring

theorem pool_conditional_ratio (plus : Bool) {n : ℕ} (hn : n≠0) (i j : Type3) :
    (poolCounts plus n i j:ℝ)/((∑ t, poolCounts plus n i t : ℕ):ℝ) =
      (if plus then assortative else disassortative) i j/marginal i := by
  let E := if plus then assortative else disassortative
  have hE : jointLaw E := by
    cases plus
    · exact disassortative_law
    · exact assortative_law
  have hnorm : ((∑ t, poolCounts plus n i t : ℕ):ℝ)/((300000*n:ℕ):ℝ)=marginal i := by
    rw [Nat.cast_sum,Finset.sum_div]
    exact (Finset.sum_congr rfl (fun t _ => pool_ratio plus hn i t)).trans (hE.2.2 i)
  have ht : ((300000*n:ℕ):ℝ)≠0 := by
    have h : (n:ℝ)≠0 := by exact_mod_cast hn
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (mul_ne_zero (by norm_num : (300000:ℝ)≠0) h)
  rw [← pool_ratio plus hn i j, ← hnorm,div_div_div_cancel_right₀ ht]

def evenFlip {N : ℕ} (hN : N%2=0) (x : Fin N) : Fin N :=
  ⟨if x.val%2=0 then x.val+1 else x.val-1, by
    have hx := x.isLt
    split <;> omega⟩

lemma evenFlip_involutive {N : ℕ} (hN : N%2=0) :
    Function.Involutive (evenFlip hN) := by
  intro x
  apply Fin.ext
  by_cases h : x.val%2=0
  · have h1 : (x.val+1)%2≠0 := by omega
    simp [evenFlip,h,h1]
  · have h1 : (x.val-1)%2=0 := by omega
    simp [evenFlip,h,h1]
    omega

lemma evenFlip_ne {N : ℕ} (hN : N%2=0) (x : Fin N) : evenFlip hN x≠x := by
  intro hx
  have h := congrArg Fin.val hx
  simp only [evenFlip] at h
  split at h <;> omega

def poolPartner (M : Counts) (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) (p : Pool M) : Pool M :=
  if h : p.1=p.2.1 then
    ⟨p.1,p.2.1,evenFlip (by rw [← h]; exact he p.1) p.2.2⟩
  else
    ⟨p.2.1,p.1,Fin.cast (hs p.1 p.2.1) p.2.2⟩

lemma poolPartner_same {M : Counts} (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) (i : Type3) (x : Fin (M i i)) :
    poolPartner M hs he ⟨i,i,x⟩ = ⟨i,i,evenFlip (he i) x⟩ := by
  unfold poolPartner
  exact dif_pos rfl

lemma poolPartner_diff {M : Counts} (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) {i j : Type3} (h : i≠j) (x : Fin (M i j)) :
    poolPartner M hs he ⟨i,j,x⟩ = ⟨j,i,Fin.cast (hs i j) x⟩ := by
  unfold poolPartner
  exact dif_neg h

lemma poolPartner_types {M : Counts} (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) (p : Pool M) :
    (poolPartner M hs he p).1=p.2.1 ∧ (poolPartner M hs he p).2.1=p.1 := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i=j
  · subst j
    rw [poolPartner_same]
    exact ⟨rfl,rfl⟩
  · rw [poolPartner_diff hs he h]
    exact ⟨rfl,rfl⟩

lemma poolPartner_involutive {M : Counts} (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) : Function.Involutive (poolPartner M hs he) := by
  rintro ⟨i,j,x⟩
  by_cases h : i=j
  · subst j
    rw [poolPartner_same,poolPartner_same,evenFlip_involutive]
  · rw [poolPartner_diff hs he h,poolPartner_diff hs he (Ne.symm h)]
    rfl

lemma poolPartner_ne {M : Counts} (hs : ∀ i j, M i j=M j i)
    (he : ∀ i, M i i%2=0) (p : Pool M) : poolPartner M hs he p ≠ p := by
  rcases p with ⟨i,j,x⟩
  intro h
  have hij := (poolPartner_types hs he ⟨i,j,x⟩).1
  rw [h] at hij
  change i=j at hij
  subst j
  rw [poolPartner_same] at h
  exact evenFlip_ne (he i) x (by simpa using h)

def toPool (plus : Bool) (n : ℕ) : Stub n ≃ Pool (poolCounts plus n) :=
  Equiv.sigmaCongrRight fun i =>
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,← pool_row plus n i])

lemma toPool_preserves_type (plus : Bool) (n : ℕ) (p : Stub n) :
    (toPool plus n p).1=p.1 := rfl

def stubPartner (plus : Bool) (n : ℕ) (p : Stub n) : Stub n :=
  (toPool plus n).symm
    (poolPartner _ (pool_symmetric plus n) (pool_even plus n) (toPool plus n p))

lemma stubPartner_involutive (plus : Bool) (n : ℕ) : Function.Involutive (stubPartner plus n) := by
  intro p
  simp only [stubPartner,Equiv.apply_symm_apply]
  rw [poolPartner_involutive (pool_symmetric plus n) (pool_even plus n) (toPool plus n p)]
  exact (toPool plus n).symm_apply_apply p

lemma stubPartner_ne (plus : Bool) (n : ℕ) (p : Stub n) : stubPartner plus n p≠p := by
  intro h
  have h' := congrArg (toPool plus n) h
  simp only [stubPartner,Equiv.apply_symm_apply] at h'
  exact poolPartner_ne _ _ _ h'

lemma stubPartner_type (plus : Bool) (n : ℕ) (p : Stub n) :
    (stubPartner plus n p).1=(toPool plus n p).2.1 := by
  have h := (poolPartner_types (pool_symmetric plus n) (pool_even plus n) (toPool plus n p)).1
  have he : toPool plus n (stubPartner plus n p) =
      poolPartner _ (pool_symmetric plus n) (pool_even plus n) (toPool plus n p) := by
    simp [stubPartner]
  rw [← he] at h
  exact h

/-- A literal involutive pairing of the labeled stubs at all compatible
sizes, preserving the exact source vertex degrees and endpoint pools. -/
theorem compatible_pairing (plus : Bool) {n : ℕ} (hn : n≠0) :
    Function.Involutive (stubPartner plus n) ∧
    (∀ p, stubPartner plus n p≠p) ∧
    (∀ p, (toPool plus n p).1=p.1 ∧
      (stubPartner plus n p).1=(toPool plus n p).2.1) ∧
    (∀ i j, (poolCounts plus n i j:ℝ)/((300000*n:ℕ):ℝ) =
      (if plus then assortative else disassortative) i j) :=
  ⟨stubPartner_involutive plus n,stubPartner_ne plus n,
    fun p => ⟨toPool_preserves_type plus n p,stubPartner_type plus n p⟩,pool_ratio plus hn⟩

#print axioms pool_conditional_ratio
#print axioms compatible_pairing

end Pairing
end
end Newman
