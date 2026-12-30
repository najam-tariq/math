import NT.NetworkScience.DeletionOrdering.CountTailBalance
import NT.NetworkScience.DeletionOrdering.UniformLaw

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace SubsetSample

variable {A : Type*} [Fintype A] [DecidableEq A]

def fixedSizeMean (k : ℕ) (f : Finset A→ℝ) : ℝ :=
  FiniteAverage.mean (fun S : Sized A k => f S.1)

def permutedSet {k : ℕ} (S : Sized A k) (e : Equiv.Perm A) : Sized A k :=
  ⟨S.1.map e.toEmbedding, (Finset.card_map _).trans S.2⟩

def moveSet {k : ℕ} (S T : Sized A k) : Equiv.Perm A :=
  (Fintype.equivOfCardEq (α := ↥S.1) (β := ↥T.1)
    (by simp only [Fintype.card_coe,S.2,T.2])).extendSubtype

lemma moveSet_mem {k : ℕ} (S T : Sized A k) (a : A) : moveSet S T a ∈ T.1 ↔ a ∈ S.1 := by
  let e : ↥S.1 ≃ ↥T.1 := Fintype.equivOfCardEq (by simp only [Fintype.card_coe,S.2,T.2])
  change e.extendSubtype a∈T.1 ↔ a∈S.1
  exact ⟨fun h => by_contra (fun ha => e.extendSubtype_not_mem a ha h), e.extendSubtype_mem a⟩

lemma permutedSet_move {k : ℕ} (S T : Sized A k) :
    permutedSet S (moveSet S T)=T := by
  apply Subtype.ext
  ext a
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    exact (moveSet_mem S T x).2 hx
  · intro h
    let e := moveSet S T
    refine Finset.mem_map.mpr ⟨e.symm a,?_ ,e.apply_symm_apply a⟩
    apply (moveSet_mem S T (e.symm a)).1
    simpa [e] using h

lemma permutedSet_trans {k : ℕ} (S : Sized A k) (e f : Equiv.Perm A) :
    permutedSet (permutedSet S e) f=permutedSet S (e.trans f) := by
  apply Subtype.ext
  exact Finset.map_map _ _ _

def permuteFiberEquiv {k : ℕ} (S T U : Sized A k) :
    {e : Equiv.Perm A // permutedSet S e=T} ≃ {e : Equiv.Perm A // permutedSet S e=U} where
  toFun e := ⟨e.1.trans (moveSet T U),by
    rw [← permutedSet_trans,e.2,permutedSet_move]⟩
  invFun e := ⟨e.1.trans (moveSet T U).symm,by
    rw [← permutedSet_trans,e.2]
    have he := congrArg (fun W => permutedSet W (moveSet T U).symm) (permutedSet_move T U).symm
    refine he.trans ?_
    change permutedSet (permutedSet T (moveSet T U)) (moveSet T U).symm=T
    rw [permutedSet_trans,Equiv.self_trans_symm]
    apply Subtype.ext
    ext a
    simp [permutedSet]⟩
  left_inv e := Subtype.ext (by ext x; simp)
  right_inv e := Subtype.ext (by ext x; simp)

theorem permutedSet_uniform {k : ℕ} (S : Sized A k) (f : Finset A→ℝ) :
    FiniteAverage.mean (fun e : Equiv.Perm A => f (permutedSet S e).1) = fixedSizeMean k f := by
  letI : Nonempty (Sized A k) := ⟨S⟩
  have hcount (T : Sized A k) :
      Fintype.card {e // permutedSet S e=T} * Fintype.card (Sized A k) = Fintype.card (Equiv.Perm A) := by
    have hconst (U : Sized A k) : Fintype.card {e // permutedSet S e=U}=
        Fintype.card {e // permutedSet S e=T} :=
      Fintype.card_congr (permuteFiberEquiv S U T)
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (permutedSet S))
    rw [Fintype.card_sigma] at h
    simpa only [hconst,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,mul_comm] using h
  exact FiniteAverage.mean_uniform_fibers (permutedSet S) hcount (fun T => f T.1)

/-- The exact-count laws have a nested coupling through the same
uniform permutation; each size still has the uniform marginal. -/
theorem fixedSizeMean_monotone (f : Finset A→ℝ) (hf : Monotone f) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ Fintype.card A) :
    fixedSizeMean k f ≤ fixedSizeMean m f := by
  obtain ⟨T,hT,hm'⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
    (show m ≤ (Finset.univ : Finset A).card by simpa)
  obtain ⟨S,hS,hk⟩ := Finset.exists_subset_card_eq (s := T) (hm'.symm ▸ hkm)
  rw [← permutedSet_uniform ⟨S,hk⟩ f,← permutedSet_uniform ⟨T,hm'⟩ f]
  apply FiniteAverage.mean_le
  intro e
  exact hf (Finset.map_subset_map.mpr hS)

theorem fixedSizeMean_antitone (f : Finset A→ℝ) (hf : Antitone f) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ Fintype.card A) :
    fixedSizeMean m f ≤ fixedSizeMean k f := by
  obtain ⟨T,hT,hm'⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset A))
    (show m ≤ (Finset.univ : Finset A).card by simpa)
  obtain ⟨S,hS,hk⟩ := Finset.exists_subset_card_eq (s := T) (hm'.symm ▸ hkm)
  rw [← permutedSet_uniform ⟨S,hk⟩ f,← permutedSet_uniform ⟨T,hm'⟩ f]
  apply FiniteAverage.mean_le
  intro e
  exact hf (Finset.map_subset_map.mpr hS)

lemma fixedSizeMean_nonneg {k : ℕ} {f : Finset A→ℝ} (hf : ∀ S, 0≤f S) :
    0≤fixedSizeMean k f :=
  div_nonneg (Finset.sum_nonneg fun S _ => hf S.1) (Nat.cast_nonneg _)

def selected (χ : A→Bool) : Finset A := Finset.univ.filter (fun a => χ a)

def masksEquivSets : (A→Bool) ≃ Finset A where
  toFun := selected
  invFun S a := decide (a∈S)
  left_inv χ := by funext a; cases h : χ a <;> simp [selected,h]
  right_inv S := by ext a; simp [selected]

def sizeIndex (S : Finset A) : Fin (Fintype.card A+1) :=
  ⟨S.card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

def sizeFiberEquiv (r : Fin (Fintype.card A+1)) :
    {S : Finset A // sizeIndex S=r} ≃ Sized A r :=
  Equiv.subtypeEquivRight fun S => ⟨congrArg Fin.val,fun h => Fin.ext (show (sizeIndex S).val=r.val from h)⟩

def binomialWeight (A : Type*) [Fintype A] (p : ℝ) (r : ℕ) : ℝ :=
  p^r*(1-p)^(Fintype.card A-r)*(Fintype.card (Sized A r):ℝ)

lemma binomialWeight_nonneg {p : ℝ} (hp₀ : 0≤p) (hp₁ : p≤1) (r : ℕ) :
    0≤binomialWeight A p r :=
  mul_nonneg (mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)) (Nat.cast_nonneg _)

/-- The independent Bernoulli law is a binomial mixture of the exact
uniform size laws, for arbitrary subset observables. -/
theorem iid_count_mixture (p : ℝ) (f : Finset A→ℝ) :
    Retention.average (fun _ : A => p) ∅ (fun χ => f (selected χ)) =
      ∑ r : Fin (Fintype.card A+1), binomialWeight A p r*fixedSizeMean r f := by
  unfold Retention.average
  have hs : (∑ χ : A→Bool, Retention.weight (fun _ : A => p) ∅ χ*f (selected χ)) =
      ∑ S : Finset A, p^S.card*(1-p)^(Fintype.card A-S.card)*f S := by
    apply Fintype.sum_equiv masksEquivSets
    intro χ
    have he : yesCount χ+noCount χ=Fintype.card A := by
      exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset A)) (fun i => χ i)
      |>.trans Finset.card_univ
    have hn : noCount χ=Fintype.card A-yesCount χ := by omega
    rw [bernoulliWeight_eq_powers,hn]
    rfl
  rw [hs,← FiniteAverage.fiber_sum sizeIndex]
  apply Finset.sum_congr rfl
  intro r _
  have ht (S : {S : Finset A // sizeIndex S=r}) : S.1.card=r.1 := congrArg Fin.val S.2
  have hh : (∑ S : {S : Finset A // sizeIndex S=r},
      p^S.1.card*(1-p)^(Fintype.card A-S.1.card)*f S.1) =
      ∑ S : {S : Finset A // sizeIndex S=r},
        p^r.1*(1-p)^(Fintype.card A-r.1)*f S.1 := by
    apply Finset.sum_congr rfl; intro S _; rw [ht S]
  rw [hh,← Finset.mul_sum]
  have he : (∑ S : {S : Finset A // sizeIndex S=r}, f S.1) = ∑ S : Sized A r, f S.1 :=
    Fintype.sum_equiv (sizeFiberEquiv r) (fun S => f S.1) (fun S : Sized A r => f S.1) (fun _ => rfl)
  rw [he]
  have hc : (Fintype.card (Sized A r):ℝ)≠0 :=
    Nat.cast_ne_zero.mpr (by rw [sized_card]; exact (Nat.choose_pos (Nat.lt_succ_iff.mp r.2)).ne')
  unfold binomialWeight fixedSizeMean FiniteAverage.mean
  field_simp

#print axioms fixedSizeMean_monotone
#print axioms iid_count_mixture

end SubsetSample
end
end Newman
