import NT.DiscreteGeometry.LiftingGap.RealFourier

namespace CohnElkies
open Filter Set
open scoped Topology
noncomputable section

theorem norm_tsummation_tail {a : ℤ → ℝ} (ha : Summable a)
    {M N : ℝ} (hN : 0<N)
    (hw : Summable (fun n : ℤ => |(n:ℝ)| * |a n|))
    (hM : (∑' n : ℤ, |(n:ℝ)| * |a n|) ≤ M)
    (I : Finset ℤ) (hI : ∀ n : ℤ, n∉I → N ≤ |(n:ℝ)|) :
    |(∑ n ∈ I, a n)-(∑' n : ℤ, a n)| ≤ M/N := by
  classical
  let b (n : ℤ) : ℝ := if n∈I then 0 else a n
  have hb : Summable b := by
    apply Summable.of_abs
    refine ha.abs.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro n
    by_cases hn : n∈I <;> simp [b,hn]
  let c (n : ℤ) : ℝ := if n∈I then a n else 0
  have hc : Summable c := by
    apply Summable.of_abs
    refine ha.abs.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro n
    by_cases hn : n∈I <;> simp [c,hn]
  have hs : (∑' n : ℤ,a n)=(∑ n ∈ I,a n)+∑' n : ℤ,b n := by
    have hx (n : ℤ) : a n=c n+b n := by
      by_cases hn : n∈I <;> simp [c,b,hn]
    calc
      _ = ∑' n : ℤ, (c n+b n) := congrArg tsum (funext hx)
      _ = _ := by
        rw [Summable.tsum_add hc hb]
        congr 1
        rw [tsum_eq_sum (s := I) (fun n hn => by simp [c,hn])]
        exact Finset.sum_congr rfl (fun n hn => by simp [c,hn])
  rw [show (∑ n ∈ I, a n)-(∑' n : ℤ, a n) = -(∑' n : ℤ, b n) by linarith only [hs],abs_neg]
  have hW : Summable (fun n : ℤ => (|(n:ℝ)| * |a n|)/N) := hw.div_const _
  have hB :
      (∑' n : ℤ,|b n|) ≤ ∑' n : ℤ,(|(n:ℝ)| * |a n|)/N := by
    refine hb.abs.tsum_le_tsum ?_ hW
    intro n
    rw [le_div_iff₀ hN]
    by_cases hn : n∈I
    · simp only [b,hn,if_true,abs_zero,zero_mul]
      positivity
    · simp only [b,hn,if_false]
      rw [mul_comm |a n| N]
      exact mul_le_mul_of_nonneg_right (hI n hn) (abs_nonneg _)
  rw [tsum_div_const] at hB
  have hnorm := norm_tsum_le_tsum_norm (f := b) (by simpa only [Real.norm_eq_abs] using hb.abs)
  rw [Real.norm_eq_abs] at hnorm
  have hnorm' : |∑' n : ℤ,b n| ≤ ∑' n : ℤ,|b n| := by
    simpa only [Real.norm_eq_abs] using hnorm
  exact hnorm'.trans (hB.trans (div_le_div_of_nonneg_right hM hN.le))

/-- Pointwise convergence with a uniform absolute weighted moment identifies
the unweighted sum. The weight is the size of the integer index. -/
theorem weighted_passage {α : Type*} {l : Filter α} [l.NeBot]
    {a : α → ℤ → ℝ} {v : ℤ → ℝ} {M B : ℝ} (hM : 0 ≤ M)
    (hA : ∀ᶠ t in l, Summable (a t) ∧
      Summable (fun n : ℤ => |(n:ℝ)| * |a t n|) ∧
      (∑' n : ℤ, |(n:ℝ)| * |a t n|) ≤ M ∧ (∑' n : ℤ,a t n)=B)
    (hL : ∀ n, Tendsto (fun t => a t n) l (𝓝 (v n))) :
    HasSum v B := by
  have hB (S : Finset ℤ) {N : ℝ} (hN : 0<N) (hS : ∀ n : ℤ, n∉S → N ≤ |(n:ℝ)|) :
      |(∑ n ∈ S,v n)-B| ≤ M/N := by
    have hF : Tendsto (fun t => ∑ n ∈ S,a t n) l (𝓝 (∑ n ∈ S,v n)) :=
      tendsto_finset_sum S (fun n _ => hL n)
    have he : ∀ᶠ t in l, |(∑ n ∈ S,a t n)-B| ≤ M/N := by
      filter_upwards [hA] with t ht
      rw [←ht.2.2.2]
      exact norm_tsummation_tail ht.1 hN ht.2.1 ht.2.2.1 S hS
    exact le_of_tendsto ((hF.sub_const B).abs) he
  rw [HasSum,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (M/ε)
  have hN0 : 0<(N:ℝ) := (div_nonneg hM hε.le).trans_lt hN
  let C := Finset.Icc (-(N:ℤ)) (N:ℤ)
  change ∀ᶠ S : Finset ℤ in atTop, dist (∑ n ∈ S,v n) B<ε
  filter_upwards [eventually_ge_atTop C] with S hCS
  have hElem (n : ℤ) (hn : n∉S) : (N:ℝ) ≤ |(n:ℝ)| := by
    have hd : n∉C := fun hn' => hn (hCS hn')
    have hL : n< -(N:ℤ) ∨ (N:ℤ)<n := by
      have he : ¬ (-(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)) := by simpa [C,Finset.mem_Icc] using hd
      omega
    rw [← Int.cast_abs]
    exact_mod_cast (show (N:ℤ) ≤ |n| by
      rcases hL with h|h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega)
  rw [Real.dist_eq]
  apply (hB S hN0 hElem).trans_lt
  rw [div_lt_iff₀ hN0]
  exact (div_lt_iff₀ hε).mp hN |>.trans_eq (mul_comm _ _)

theorem weighted_limit_summable {α : Type*} {l : Filter α} [l.NeBot]
    {a : α → ℤ → ℝ} {v : ℤ → ℝ} {M : ℝ}
    (hA : ∀ᶠ t in l, Summable (fun n : ℤ => |(n:ℝ)| * |a t n|) ∧
      (∑' n : ℤ, |(n:ℝ)| * |a t n|) ≤ M)
    (hL : ∀ n, Tendsto (fun t => a t n) l (𝓝 (v n))) :
    Summable (fun n : ℤ => |(n:ℝ)| * |v n|) := by
  refine summable_of_sum_le (c := M) (fun n => mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  intro S
  have hT : Tendsto (fun t => ∑ n ∈ S, |(n:ℝ)| * |a t n|) l
      (𝓝 (∑ n ∈ S, |(n:ℝ)| * |v n|)) :=
    tendsto_finset_sum S (fun n _ => (hL n).abs.const_mul _)
  apply le_of_tendsto hT
  filter_upwards [hA] with t h
  exact (h.1.sum_le_tsum S (fun n _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans h.2

end
end CohnElkies
