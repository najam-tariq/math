import Witness.GraphRoots

namespace FeigenbaumTangency

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive intercepts with scale q^(2n) give negative roots with
scale q^n, and the limiting rescaled root is −√A. Both eventual
existence and the root asymptotic are conclusions. -/
theorem quadratic_chart_root_asymptotics (D : QuadraticChart E) (K : CenterGraphs D)
    {q A : ℝ} (hq : 0<q) (hq1 : q<1) (hA : 0<A)
    (hscale : Tendsto (fun n : ℕ => K.graph n 0/(q^n)^2) atTop (𝓝 A)) :
    ∃ t : ℕ→ℝ,
      (∀ᶠ n in atTop, t n∈Ioo (-D.r) 0 ∧ error D K n (t n)=0) ∧
      Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n => t n/q^n) atTop (𝓝 (-Real.sqrt A)) := by
  have hpow : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos hq]; exact hq1)
  have hps : Tendsto (fun n : ℕ => (q^n)^2) atTop (𝓝 0) := by simpa using hpow.pow 2
  have hc : Tendsto (fun n => K.graph n 0) atTop (𝓝 0) := by
    have hh := hscale.mul hps
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    exact div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hq.ne'))
  have hpos : ∀ᶠ n in atTop, 0<K.graph n 0 := by
    filter_upwards [hscale.eventually (lt_mem_nhds hA)] with n hn
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos (pow_pos hq _))).mp hn
  have hr := exists_unique_negative_roots D K hpos hc
  classical
  let t (n : ℕ) : ℝ :=
    if h : ∃! x : ℝ, x∈Ioo (-D.r) 0 ∧ error D K n x=0 then
      Classical.choose h.exists else 0
  have hroot : ∀ᶠ n in atTop, t n∈Ioo (-D.r) 0 ∧ error D K n (t n)=0 := by
    filter_upwards [hr] with n hn
    simpa only [t,dif_pos hn] using hn.exists.choose_spec
  have hε : Tendsto (fun n => K.epsilon n*D.C) atTop (𝓝 0) := by
    simpa only [zero_mul] using K.epsilon_zero.mul_const D.C
  have hb : ∀ᶠ n in atTop, (t n)^2/4≤K.graph n 0 := by
    filter_upwards [hroot,hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
      with n hn he
    have hl := D.z_bound (t n) (Ioo_subset_Icc_self hn.1)
    have hd := (le_abs_self _).trans (graph_value_error D K n (Ioo_subset_Icc_self hn.1))
    have hmul := mul_le_mul_of_nonneg_right he.le (sq_nonneg (t n))
    have hz : D.z (t n)=K.graph n (D.u (t n)) := sub_eq_zero.mp hn.2
    linarith only [hl,hd,hmul,hz]
  have ht0 : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero_norm' (f:=t) (a:=fun n => Real.sqrt (4*K.graph n 0))
    · filter_upwards [hb] with n hn
      rw [Real.norm_eq_abs]
      apply (Real.le_sqrt (abs_nonneg _) (by nlinarith only [hn,sq_nonneg (t n)])).2
      rw [sq_abs]
      linarith only [hn]
    · simpa using (hc.const_mul (4:ℝ)).sqrt
  have htleft : Tendsto t atTop (𝓝[<] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0,hroot.mono fun _ h => h.1.2⟩
  have he : Tendsto (fun n => (K.graph n (D.u (t n))-K.graph n 0)/(t n)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hε
    filter_upwards [hroot] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (t n))]
    exact (div_le_iff₀ (sq_pos_of_neg hn.1.2)).mpr
      (graph_value_error D K n (Ioo_subset_Icc_self hn.1))
  have hratio : Tendsto (fun n => K.graph n 0/(t n)^2) atTop (𝓝 1) := by
    have hh := (D.z_quadratic.comp htleft).sub he
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hroot] with n hn
    have hz : D.z (t n)=K.graph n (D.u (t n)) := sub_eq_zero.mp hn.2
    change D.z (t n)/(t n)^2-(K.graph n (D.u (t n))-K.graph n 0)/(t n)^2=_
    rw [← sub_div,hz,sub_sub_cancel]
  have hlimsq : Tendsto (fun n => (t n/q^n)^2) atTop (𝓝 A) := by
    have hh := hscale.div hratio (one_ne_zero : (1:ℝ)≠0)
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hroot,hpos] with n hn hcn
    have htn : t n≠0 := hn.1.2.ne
    have hqn : q^n≠0 := pow_ne_zero _ hq.ne'
    change (K.graph n 0/(q^n)^2)/(K.graph n 0/(t n)^2)=(t n/q^n)^2
    field_simp [htn,hqn,hcn.ne']
  refine ⟨t,hroot,ht0,?_⟩
  apply hlimsq.sqrt.neg.congr'
  filter_upwards [hroot] with n hn
  have hneg : t n/q^n<0 := div_neg_of_neg_of_pos hn.1.2 (pow_pos hq _)
  change -Real.sqrt ((t n/q^n)^2)=t n/q^n
  rw [Real.sqrt_sq_eq_abs,abs_of_neg hneg,neg_neg]

#print axioms quadratic_chart_root_asymptotics

end FeigenbaumTangency
