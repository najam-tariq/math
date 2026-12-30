import Mathlib

open Finset Filter
open scoped Topology BigOperators

namespace Newman

/-- Removing d labels, c of them in the category of interest, changes
the category probability by at most d/(N-d). -/
theorem exposure_ratio_error {N C d c : ℝ}
    (hN : 0<N) (hC : 0≤C) (hCN : C≤N)
    (hc : 0≤c) (hcd : c≤d) (hdN : d<N) :
    |(C-c)/(N-d)-C/N| ≤ d/(N-d) := by
  have hd := hc.trans hcd
  have hden : 0<N-d := sub_pos.mpr hdN
  have hq₀ : 0≤C/N := div_nonneg hC hN.le
  have hq₁ : C/N≤1 := (div_le_one hN).mpr hCN
  have hM : 0≤d*(C/N) := mul_nonneg hd hq₀
  have hU : d*(C/N)≤d := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq₁ hd
  have hEq : (C-c)/(N-d)-C/N=(d*(C/N)-c)/(N-d) := by
    field_simp [hN.ne',hden.ne']
    ring
  rw [hEq,abs_div,abs_of_pos hden]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) hden.le

/-- A fixed bound on the number of unavailable pool labels gives a
vanishing distortion as the pool grows. -/
theorem exposure_error_tendsto {K B : ℝ} (hK : 0<K) (hB : 0≤B)
    (d c : ℕ→ℝ) (C : ℕ→ℝ)
    (hC : ∀ n, 0≤C n ∧ C n≤K*(n:ℝ)) (hcd : ∀ n, 0≤c n ∧ c n≤d n)
    (hd : ∀ n, d n≤B) :
    Tendsto (fun n => (C n-c n)/(K*(n:ℝ)-d n)-C n/(K*(n:ℝ))) atTop (𝓝 0) := by
  have hLarge : Tendsto (fun n : ℕ => K*(n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hK
  have hLarge' : Tendsto (fun n : ℕ => K*(n:ℝ)-B) atTop atTop :=
    hLarge.atTop_add (tendsto_const_nhds (x := -B))
  have hinv : Tendsto (fun n : ℕ => (K*(n:ℝ)-B)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLarge'
  have hup : Tendsto (fun n : ℕ => B/(K*(n:ℝ)-B)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using hinv.const_mul B
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hup
  filter_upwards [hLarge.eventually (eventually_gt_atTop B)] with n hn
  have hdN := (hd n).trans_lt hn
  have h0 : 0<K*(n:ℝ) := hB.trans_lt hn
  calc
    _ ≤ d n/(K*(n:ℝ)-d n) :=
      exposure_ratio_error h0 (hC n).1 (hC n).2 (hcd n).1 (hcd n).2 hdN
    _ ≤ B/(K*(n:ℝ)-d n) := div_le_div_of_nonneg_right (hd n) (sub_nonneg.mpr hdN.le)
    _ ≤ B/(K*(n:ℝ)-B) :=
      div_le_div_of_nonneg_left hB (sub_pos.mpr hn) (sub_le_sub_left (hd n) _)


/-- The probabilities of any fixed finite sequence of choices differ
by no more than the sum of the one-step errors. This applies to
conditional transition probabilities along one prescribed history. -/
theorem product_history_error {I : Type*} (S : Finset I) (p q : I→ℝ)
    (hp : ∀ i∈S, p i∈Set.Icc (0:ℝ) 1) (hq : ∀ i∈S, q i∈Set.Icc (0:ℝ) 1) :
    |(∏ i∈S, p i)-(∏ i∈S, q i)| ≤ ∑ i∈S, |p i-q i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hp' : ∀ i∈S, p i∈Set.Icc (0:ℝ) 1 := fun i hi => hp i (mem_insert_of_mem hi)
    have hq' : ∀ i∈S, q i∈Set.Icc (0:ℝ) 1 := fun i hi => hq i (mem_insert_of_mem hi)
    have hpa := hp a (mem_insert_self _ _)
    have hsq₀ : 0≤∏ i∈S, q i := Finset.prod_nonneg fun i hi => (hq' i hi).1
    have hsq₁ : (∏ i∈S, q i)≤1 := Finset.prod_le_one
      (fun i hi => (hq' i hi).1) (fun i hi => (hq' i hi).2)
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    have he : p a*(∏ i∈S, p i)-q a*(∏ i∈S, q i) =
        (p a-q a)*(∏ i∈S, q i)+p a*((∏ i∈S, p i)-(∏ i∈S, q i)) := by ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ |p a-q a| + (∑ i∈S, |p i-q i|) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hsq₀,abs_of_nonneg hpa.1]
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq₁ (abs_nonneg (p a-q a))
        · calc
            _ ≤ 1*|(∏ i∈S, p i)-(∏ i∈S, q i)| := mul_le_mul_of_nonneg_right hpa.2 (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact ih hp' hq'

#print axioms exposure_error_tendsto
#print axioms product_history_error

end Newman
