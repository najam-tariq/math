import NT.NetworkScience.DeletionOrdering.MovingTableMasks

open Finset Filter
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace SubsetSample

lemma eventually_le_of_ratio_size_pos (size K : ℕ→ℕ) (p : ℝ) (hp : 0<p)
    (hsize : Tendsto (fun n => (size n:ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (K n:ℝ)/(size n:ℝ)) atTop (𝓝 p)) (r : ℕ) :
    ∀ᶠ n in atTop, r ≤ K n := by
  have hhalf : 0<p/2 := by linarith
  have hlt : ∀ᶠ n in atTop, p/2<(K n:ℝ)/(size n:ℝ) :=
    (tendsto_order.1 hK).1 _ (by linarith)
  filter_upwards [hlt,hsize.eventually (eventually_ge_atTop ((r:ℝ)/(p/2))),
    hsize.eventually (eventually_gt_atTop (0:ℝ))] with n hn hnr hpos
  have he := (div_le_iff₀ hhalf).1 hnr
  have hKn := (lt_div_iff₀ hpos).1 hn
  exact (Nat.cast_le (α := ℝ)).mp (show (r:ℝ) ≤ (K n:ℝ) by linarith only [he,hKn])

theorem normalized_desc_sizes (size K : ℕ→ℕ) (p : ℝ) (hp : 0<p)
    (hsize : Tendsto (fun n => (size n:ℝ)) atTop atTop)
    (hK : Tendsto (fun n => (K n:ℝ)/(size n:ℝ)) atTop (𝓝 p)) (r : ℕ) :
    Tendsto (fun n => ((K n).descFactorial r:ℝ)/(size n:ℝ)^r) atTop (𝓝 (p^r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hInv : Tendsto (fun n => (size n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsize
    have hsmall : Tendsto (fun n => (r:ℝ)/(size n:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (r:ℝ)
    have hfactor : Tendsto (fun n => (K n:ℝ)/(size n:ℝ)-(r:ℝ)/(size n:ℝ)) atTop (𝓝 p) := by
      simpa only [sub_zero] using hK.sub hsmall
    rw [pow_succ]
    apply (ih.mul hfactor).congr'
    filter_upwards [eventually_le_of_ratio_size_pos size K p hp hsize hK r,
      hsize.eventually (eventually_gt_atTop (0:ℝ))] with n hr hn
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hr,pow_succ]
    field_simp [hn.ne'] <;> ring

/-- The moving-table limit holds along any divergent sequence of
population sizes, including subsequences chosen from feasible tables. -/
theorem patternRatio_sizes (size N K : ℕ→ℕ) (a b : ℕ) (p q : ℝ) (hp : 0<p) (hpq : p<q)
    (hsize : Tendsto (fun n => (size n:ℝ)) atTop atTop)
    (hle : ∀ᶠ n in atTop, K n ≤ N n)
    (hK : Tendsto (fun n => (K n:ℝ)/(size n:ℝ)) atTop (𝓝 p))
    (hN : Tendsto (fun n => (N n:ℝ)/(size n:ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n => patternRatio (N n) (K n) a b) atTop
      (𝓝 ((p/q)^a*(1-p/q)^b)) := by
  have hq := hp.trans hpq
  have hqp : 0<q-p := sub_pos.mpr hpq
  have hR : Tendsto (fun n => ((N n-K n:ℕ):ℝ)/(size n:ℝ)) atTop (𝓝 (q-p)) := by
    apply (hN.sub hK).congr'
    filter_upwards [hle] with n hn
    rw [Nat.cast_sub hn,sub_div]
  have hNum := (normalized_desc_sizes size K p hp hsize hK a).mul
    (normalized_desc_sizes size (fun n => N n-K n) (q-p) hqp hsize hR b)
  have hDen := normalized_desc_sizes size N q hq hsize hN (a+b)
  have hh := hNum.div hDen (pow_ne_zero _ hq.ne')
  have hEq : p^a*(q-p)^b/q^(a+b)=(p/q)^a*(1-p/q)^b := by
    have he : (q-p)/q=1-p/q := by rw [sub_div,div_self hq.ne']
    rw [← he,div_pow,div_pow,div_mul_div_comm,pow_add]
  rw [hEq] at hh
  apply hh.congr'
  filter_upwards [hle,eventually_le_of_ratio_size_pos size K p hp hsize hK a,
    eventually_le_of_ratio_size_pos size (fun n => N n-K n) (q-p) hqp hsize hR b,
    hsize.eventually (eventually_gt_atTop (0:ℝ))] with n hn ha hb hn₁
  rw [patternRatio_desc hn ha hb]
  change ((((K n).descFactorial a:ℝ)/(size n:ℝ)^a) *
    ((((N n-K n).descFactorial b:ℝ))/(size n:ℝ)^b)) /
      (((N n).descFactorial (a+b):ℝ)/(size n:ℝ)^(a+b)) = _
  rw [div_mul_div_comm,← pow_add,div_div_div_cancel_right₀ (pow_ne_zero _ hn₁.ne')]

end SubsetSample

namespace Match

open SubsetSample

theorem tableObservable_sizes
    {A : ℕ→Type*} [∀ n, Fintype (A n)] {I L : Type*} [DecidableEq I] [Fintype L] [DecidableEq L]
    (size : ℕ→ℕ) (color : ∀ n, A n→I) (M : ℕ→I→I→ℕ)
    [∀ n, Nonempty (Full (color n) (M n))]
    (i : I) (e : ∀ n : ℕ, L ↪ Row (color n) i)
    (p q : ℝ) (hp : 0<p) (hpq : p<q)
    (hsize : Tendsto (fun n => (size n:ℝ)) atTop atTop)
    (hle : ∀ᶠ n in atTop, M n i i ≤ Fintype.card (Row (color n) i))
    (hK : Tendsto (fun n => (M n i i:ℝ)/(size n:ℝ)) atTop (𝓝 p))
    (hN : Tendsto (fun n => (Fintype.card (Row (color n) i):ℝ)/(size n:ℝ)) atTop (𝓝 q))
    (g : (L→Bool)→ℝ) :
    Tendsto (fun n => tableObservable (color n) (M n) i (e n) g) atTop
      (𝓝 (iidExpectation (p/q) g)) := by
  simp only [tableObservable_eq_sum,iidExpectation,bernoulliWeight_eq_powers]
  apply tendsto_finset_sum
  intro mask _
  apply Tendsto.mul_const
  have hh := patternRatio_sizes size (fun n => Fintype.card (Row (color n) i))
    (fun n => M n i i) (yesCount mask) (noCount mask) p q hp hpq hsize hle hK hN
  apply hh.congr'
  filter_upwards [eventually_le_of_ratio_size_pos size (fun n => M n i i) p hp hsize hK (yesCount mask)]
    with n hn
  exact (tableMaskProbability_eq (color n) (M n) i (e n) mask hn).symm

lemma tableMaskProbability_zero_of_too_many
    {A I L : Type*} [Fintype A] [DecidableEq I] [Fintype L] [DecidableEq L]
    (color : A→I) (M : I→I→ℕ) (i : I)
    (e : L ↪ Row color i) (mask : L→Bool) (h : M i i < yesCount mask) :
    tableMaskProbability color M i e mask = 0 := by
  unfold tableMaskProbability FiniteAverage.mean
  have hh (p : Full color M) : readMask e (rowInternal p i) ≠ mask := by
    intro he
    have hs := (agrees_iff_readMask e mask (rowInternal p i)).2 he
    have hc := Finset.card_le_card hs.1
    rw [yesLabels_card,rowInternal_card] at hc
    exact (not_le_of_gt h) hc
  simp [hh]

theorem tableObservable_binding_independent
    {A I L : Type*} [Fintype A] [DecidableEq I] [Fintype L] [DecidableEq L]
    (color : A→I) (M : I→I→ℕ) [Nonempty (Full color M)] (i : I)
    (e f : L ↪ Row color i) (g : (L→Bool)→ℝ) :
    tableObservable color M i e g = tableObservable color M i f g := by
  simp only [tableObservable_eq_sum]
  apply Finset.sum_congr rfl
  intro mask _
  by_cases hm : yesCount mask ≤ M i i
  · rw [tableMaskProbability_eq color M i e mask hm,tableMaskProbability_eq color M i f mask hm]
  · rw [tableMaskProbability_zero_of_too_many color M i e mask (lt_of_not_ge hm),
      tableMaskProbability_zero_of_too_many color M i f mask (lt_of_not_ge hm)]

#print axioms tableObservable_sizes

end Match
end
end Newman
