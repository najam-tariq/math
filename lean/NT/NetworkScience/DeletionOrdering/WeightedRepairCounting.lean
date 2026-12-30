import NT.NetworkScience.DeletionOrdering.WeightedMatchingLaw

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace Match

variable {X B C : Type*} [Fintype X]

def level (d : X→ℕ) (k : ℕ) : Finset X := Finset.univ.filter (fun p => d p=k)

def lowLevels (d : X→ℕ) (k : ℕ) : Finset X := Finset.univ.filter (fun p => d p≤k)

@[simp] lemma mem_level (d : X→ℕ) (k : ℕ) (p : X) : p∈level d k ↔ d p=k := by
  simp [level]

@[simp] lemma mem_lowLevels (d : X→ℕ) (k : ℕ) (p : X) : p∈lowLevels d k ↔ d p≤k := by
  simp [lowLevels]

lemma lowLevels_succ (d : X→ℕ) (k : ℕ) :
    lowLevels d (k+1)=lowLevels d k∪level d (k+1) := by
  ext p
  simp only [mem_lowLevels,Finset.mem_union,mem_level]
  omega

/-- Count weighted repair moves. Distinct forward moves have distinct
reverse certificates. Degree bounds on the two sides control the mass
of one defect level in terms of all lower defect levels. -/
theorem repair_level_bound (w : X→ℝ) (hw : ∀ p,0≤w p) (d : X→ℕ) (k : ℕ)
    (F : X→Finset B) (G : X→Finset C)
    (f : (Σ _ : X,B)→(Σ _ : X,C)) {L U : ℕ} {R : ℝ} (hR : 0≤R)
    (hL : ∀ p∈level d (k+1), L≤(F p).card)
    (hU : ∀ q∈lowLevels d k, (G q).card≤U)
    (hf : ∀ m∈(level d (k+1)).sigma F, f m∈(lowLevels d k).sigma G)
    (hi : Set.InjOn f ((level d (k+1)).sigma F : Set (Σ _ : X,B)))
    (hweight : ∀ m∈(level d (k+1)).sigma F, w m.1≤R*w (f m).1) :
    (L:ℝ)*(∑ p ∈ level d (k+1), w p)≤(R*U)*(∑ q ∈ lowLevels d k,w q) := by
  let S := (level d (k+1)).sigma F
  let T := (lowLevels d k).sigma G
  calc
    _ ≤ ∑ m ∈ S, w m.1 := by
      rw [Finset.mul_sum,Finset.sum_sigma]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL p hp) (hw p)
    _ ≤ ∑ m ∈ S, R*w (f m).1 := Finset.sum_le_sum hweight
    _ = ∑ n ∈ S.image f, R*w n.1 := (Finset.sum_image (f := fun n : Σ _ : X,C => R*w n.1) hi).symm
    _ ≤ ∑ n ∈ T, R*w n.1 := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
      exact hf m hm) (fun n _ _ => mul_nonneg hR (hw n.1))
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.sum_sigma]
      apply Finset.sum_le_sum
      intro q hq
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hU' : ((G q).card:ℝ)≤(U:ℝ) := by exact_mod_cast hU q hq
      calc
        _ ≤ (U:ℝ)*(R*w q) := mul_le_mul_of_nonneg_right hU' (mul_nonneg hR (hw q))
        _ = _ := by ring

/-- Iterating a constant repair ratio over a fixed number of strata
shows that the zero-defect level has a fixed share of their weight. -/
theorem lowLevels_weight_le (w : X→ℝ) (d : X→ℕ)
    {T : ℝ} (hT : 0≤T) (K : ℕ)
    (h : ∀ k<K, (∑ p ∈ level d (k+1), w p) ≤ T*(∑ p ∈ lowLevels d k, w p)) :
    (∑ p ∈ lowLevels d K, w p) ≤ (1+T)^K*(∑ p ∈ level d 0, w p) := by
  induction K with
  | zero =>
    have he : lowLevels d 0=level d 0 := by ext p; simp
    rw [he,pow_zero,one_mul]
  | succ k ih =>
    have hdis : Disjoint (lowLevels d k) (level d (k+1)) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      have hl := (mem_lowLevels _ _ _).mp hp
      have hr := (mem_level _ _ _).mp hq
      omega
    rw [lowLevels_succ,Finset.sum_union hdis]
    calc
      _ ≤ (∑ p ∈ lowLevels d k,w p)+T*(∑ p ∈ lowLevels d k,w p) :=
        add_le_add_right (h k (Nat.lt_succ_self k)) _
      _ = (1+T)*(∑ p ∈ lowLevels d k,w p) := by ring
      _ ≤ (1+T)*((1+T)^k*(∑ p ∈ level d 0,w p)) :=
        mul_le_mul_of_nonneg_left (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (by positivity)
      _ = _ := by rw [pow_succ']; ring

#print axioms repair_level_bound
#print axioms lowLevels_weight_le

end Match
end
end Newman
