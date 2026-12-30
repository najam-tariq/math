import NT.NetworkScience.NetworkStability.Unstructured
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

namespace May

open Finset
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sourceLaw {α : Type*} [Fintype α] (w : α→ℝ) (f : α→Links ι)
    (hw : ∀ a, 0≤w a) (hs : (∑ a, w a)=1) : MaskLaw ι where
  mass S := ∑ a, if f a=S then w a else 0
  nonneg S := sum_nonneg (fun a _=>by split <;> simp [hw])
  total := by
    classical
    rw [sum_comm]
    simpa using hs

theorem sourceInclusion {α : Type*} [Fintype α] (w : α→ℝ) (f : α→Links ι)
    (hw : ∀ a, 0≤w a) (hs : (∑ a, w a)=1) (E : Links ι) :
    inclusion (sourceLaw w f hw hs) E = ∑ a, if E⊆f a then w a else 0 := by
  classical
  unfold inclusion
  change (∑ S : Links ι, if E⊆S then (∑ a, if f a=S then w a else 0) else 0) = _
  have he (S : Links ι) :
      (if E⊆S then (∑ a, if f a=S then w a else 0) else 0) =
      ∑ a, if f a=S then (if E⊆f a then w a else 0) else 0 := by
    by_cases hS : E⊆S
    · rw [if_pos hS]
      exact sum_congr rfl (fun a _=>by split <;> simp_all)
    · rw [if_neg hS]
      symm
      exact sum_eq_zero (fun a _=>by split <;> simp_all)
  simp_rw [he]
  rw [sum_comm]
  simp

theorem productEvent {β : ι→Type*} [∀ i, Fintype (β i)]
    (w : ∀ i, β i→ℝ) (P : ∀ i, β i→Prop) [∀ i, DecidablePred (P i)] :
    (∑ ω : ∀ i, β i, if ∀ i, P i (ω i) then (∏ i, w i (ω i)) else 0) =
      ∏ i, ∑ a, if P i a then w i a else 0 := by
  classical
  rw [Fintype.prod_sum]
  refine sum_congr rfl (fun ω _=>?_ )
  by_cases h : ∀ i, P i (ω i)
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem totalProduct {β : ι→Type*} [∀ i, Fintype (β i)]
    (w : ∀ i, β i→ℝ) (h : ∀ i, (∑ a, w i a)=1) :
    (∑ ω : ∀ i, β i, ∏ i, w i (ω i))=1 := by
  rw [←Fintype.prod_sum]
  simp [h]

def uniformSubsetWeight {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (m : ℕ) (S : Finset α) : ℝ :=
  if S∈U.powersetCard m then (Nat.choose U.card m:ℝ)⁻¹ else 0

theorem uniformSubset_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (m : ℕ) (S : Finset α) : 0≤uniformSubsetWeight U m S := by
  unfold uniformSubsetWeight
  split <;> positivity

theorem uniformSubset_total {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (m : ℕ) (hm : m≤U.card) : (∑ S, uniformSubsetWeight U m S)=1 := by
  classical
  unfold uniformSubsetWeight
  rw [←sum_filter]
  have h : (univ : Finset (Finset α)).filter (fun S=>S∈U.powersetCard m)=U.powersetCard m :=
    by ext; simp
  rw [h,sum_const,card_powersetCard,nsmul_eq_mul,mul_inv_cancel₀]
  exact_mod_cast (Nat.choose_pos hm).ne'

theorem uniformSubset_containing_card {α : Type*} [DecidableEq α]
    {U E : Finset α} (hE : E⊆U) {m : ℕ} (hm : E.card≤m) :
    ((U.powersetCard m).filter (fun S=>E⊆S)).card =
       Nat.choose (U.card-E.card) (m-E.card) := by
  classical
  let T := (U\E).powersetCard (m-E.card)
  have hImage : T.image (fun S=>S∪E)=(U.powersetCard m).filter (fun S=>E⊆S) := by
    ext S
    rw [mem_image,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨A,hA,rfl⟩
      have hA' := mem_powersetCard.mp hA
      have hD : Disjoint A E := disjoint_left.mpr (fun i hi=> (mem_sdiff.mp (hA'.1 hi)).2)
      refine ⟨⟨union_subset (hA'.1.trans sdiff_subset) hE,?_⟩,subset_union_right⟩
      rw [card_union_of_disjoint hD,hA'.2]
      omega
    · rintro ⟨⟨hS,hCard⟩,hSE⟩
      refine ⟨S\E,mem_powersetCard.mpr ⟨(fun i hi=>mem_sdiff.mpr ⟨hS (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩),?_⟩,
        sdiff_union_of_subset hSE⟩
      rw [card_sdiff_of_subset hSE,hCard]
  rw [←hImage,card_image_of_injOn]
  · rw [card_powersetCard,card_sdiff_of_subset hE]
  · intro A hA B hB h
    change A∪E=B∪E at h
    ext i
    have hA' := (mem_powersetCard.mp hA).1
    have hB' := (mem_powersetCard.mp hB).1
    constructor
    · intro hi
      have hnot := (mem_sdiff.mp (hA' hi)).2
      have he : i∈B∪E := h ▸ mem_union_left E hi
      exact (mem_union.mp he).resolve_right hnot
    · intro hi
      have hnot := (mem_sdiff.mp (hB' hi)).2
      have he : i∈A∪E := h.symm ▸ mem_union_left E hi
      exact (mem_union.mp he).resolve_right hnot

theorem uniformSubset_event {α : Type*} [Fintype α] [DecidableEq α]
    {U E : Finset α} (hE : E⊆U) {m : ℕ} (hm : E.card≤m) :
    (∑ S, if E⊆S then uniformSubsetWeight U m S else 0) =
      (Nat.choose (U.card-E.card) (m-E.card):ℝ)/(Nat.choose U.card m:ℝ) := by
  classical
  unfold uniformSubsetWeight
  have h (S : Finset α) :
      (if E⊆S then (if S∈U.powersetCard m then (Nat.choose U.card m:ℝ)⁻¹ else 0) else 0) =
      if S∈(U.powersetCard m).filter (fun A=>E⊆A) then (Nat.choose U.card m:ℝ)⁻¹ else 0 := by
    simp only [mem_filter]
    split <;> split <;> simp_all
  simp_rw [h]
  rw [←sum_filter]
  have hF : (univ : Finset (Finset α)).filter (fun S=> S∈(U.powersetCard m).filter (fun A=>E⊆A)) =
      (U.powersetCard m).filter (fun A=>E⊆A) := by ext; simp
  rw [hF,sum_const,nsmul_eq_mul,uniformSubset_containing_card hE hm,div_eq_mul_inv]

theorem choose_step {N m : ℕ} (hm : m≤N) :
    (Nat.choose N m:ℝ)/(Nat.choose (N+1) (m+1):ℝ) = (m+1:ℝ)/(N+1:ℝ) := by
  have hn : 0 < (N+1:ℝ) := by positivity
  have hp : 0<(Nat.choose (N+1) (m+1):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hm)
  apply (div_eq_div_iff hp.ne' hn.ne').mpr
  exact_mod_cast (show Nat.choose N m*(N+1) = (m+1)*Nat.choose (N+1) (m+1) by
    simpa only [Nat.mul_comm] using Nat.add_one_mul_choose_eq N m)

theorem choose_ratio_le (k : ℕ) {N m : ℕ} (hkm : k≤m) (hmN : m≤N) :
    (Nat.choose (N-k) (m-k):ℝ)/(Nat.choose N m:ℝ) ≤ ((m:ℝ)/(N:ℝ))^k := by
  induction k generalizing N m with
  | zero =>
    have hpos : 0<(Nat.choose N m:ℝ) := by exact_mod_cast Nat.choose_pos hmN
    simp [hpos.ne']
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
    have hmN' : m≤N := by omega
    have hsub₁ : N+1-(k+1)=N-k := by omega
    have hsub₂ : m+1-(k+1)=m-k := by omega
    simp only [Nat.succ_eq_add_one,hsub₁,hsub₂,Nat.cast_succ]
    have hpos : 0<(Nat.choose N m:ℝ) := by exact_mod_cast Nat.choose_pos hmN'
    have hratio : (m:ℝ)/(N:ℝ) ≤ (m+1:ℝ)/(N+1:ℝ) := by
      by_cases hN : N=0
      · subst N; simp; positivity
      · apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN) (by positivity)).mpr
        have hh : (m:ℝ)≤N := by exact_mod_cast hmN'
        linarith only [hh]
    calc
      _ = ((Nat.choose (N-k) (m-k):ℝ)/(Nat.choose N m:ℝ))*
          ((Nat.choose N m:ℝ)/(Nat.choose (N+1) (m+1):ℝ)) := by field_simp [hpos.ne']
      _ ≤ ((m:ℝ)/(N:ℝ))^k * ((m+1:ℝ)/(N+1:ℝ)) := by
        rw [choose_step hmN']
        exact mul_le_mul_of_nonneg_right (ih (by omega) hmN') (by positivity)
      _ ≤ ((m+1:ℝ)/(N+1:ℝ))^(k+1) := by
        rw [pow_succ]
        gcongr

theorem uniformSubset_bound {α : Type*} [Fintype α] [DecidableEq α]
    {U E : Finset α} (hE : E⊆U) {m : ℕ} (hm : m≤U.card) :
    (∑ S, if E⊆S then uniformSubsetWeight U m S else 0) ≤
      ((m:ℝ)/(U.card:ℝ))^E.card := by
  by_cases h : E.card≤m
  · rw [uniformSubset_event hE h]
    exact choose_ratio_le _ h hm
  · have hzero (S : Finset α) : (if E⊆S then uniformSubsetWeight U m S else 0)=0 := by
      unfold uniformSubsetWeight
      split
      · next hsub =>
        refine if_neg (fun hS=>?_ )
        exact h (by simpa [(mem_powersetCard.mp hS).2] using card_le_card hsub)
      · rfl
    simp_rw [hzero,sum_const_zero]
    positivity

#print axioms uniformSubset_containing_card
#print axioms choose_ratio_le
end
end May
