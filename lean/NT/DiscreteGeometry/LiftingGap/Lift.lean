import NT.DiscreteGeometry.LiftingGap.FirstMoment
import NT.DiscreteGeometry.LiftingGap.WeightedLimit

namespace CohnElkies
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def rightSlopeAt (g : ℝ → ℝ) (n : ℤ) (a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (g ((n:ℝ)+r)-g n)/r) (𝓝[>] 0) (𝓝 a)

namespace OptimalInput
variable {f : ℝ → ℝ} {b : ℝ}

theorem off_center_bound (h : OptimalInput f b) {n : ℤ} (hn : n≠0) (r : ℝ) :
    0 ≤ realTransform f (n+r) ∧ realTransform f (n+r) ≤ f 0-realTransform f r := by
  refine ⟨h.sign_F _,?_⟩
  let V (j : ℤ) := realTransform f (r+j)
  let T (j : ℤ) := if j=0 then 0 else V j
  have hV : Summable V := h.abs_fourier_samples r
  have hT : Summable T := by
    refine Summable.of_nonneg_of_le ?_ ?_ hV
    · intro j; by_cases hj : j=0 <;> simp [T,hj,V,h.sign_F]
    · intro j; by_cases hj : j=0 <;> simp [T,hj,V,h.sign_F]
  have hv := hV.tsum_eq_add_tsum_ite (0:ℤ)
  have hh : V 0=realTransform f r := by simp [V]
  rw [hh] at hv
  change (∑' j : ℤ, realTransform f (r+j)) = realTransform f r + ∑' j : ℤ,T j at hv
  rw [h.sum_F] at hv
  have ht := hT.le_tsum n (fun j _ => by by_cases hj : j=0 <;> simp [T,hj,V,h.sign_F])
  change (if n=0 then 0 else realTransform f (r+n)) ≤ _ at ht
  rw [if_neg hn] at ht
  rw [add_comm]
  linarith only [hv,ht]

theorem transform_right_difference (h : OptimalInput f b) {n : ℤ} (hn : n≠0) :
    Tendsto (fun r : ℝ => realTransform f ((n:ℝ)+r)/r) (𝓝[>] 0) (𝓝 0) := by
  let K := 2*Real.pi^2*(∫ t,t^2*|f t|)
  have hT : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝 0) := by
    have hI : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hI.const_mul K
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  apply squeeze_zero' (hr.mono fun r hr0 => div_nonneg (h.sign_F _) hr0.le) ?_ hT
  filter_upwards [hr] with r hr
  rw [div_le_iff₀ hr]
  exact ((h.off_center_bound hn r).2.trans (h.transform_quadratic_bound r)).trans_eq (by
    unfold K
    ring)

theorem f_quotient_limit (h : OptimalInput f b) {g : ℝ → ℝ}
    (hLift : g=fun t => realTransform f t-f t) {a : ℤ → ℝ}
    (hS : ∀ n : ℤ, n≠0 → rightSlopeAt g n (a n)) {n : ℤ} (hn : n≠0) :
    Tendsto (fun r : ℝ => f ((n:ℝ)+r)/r) (𝓝[>] 0) (𝓝 (-a n)) := by
  have hg0 : g n=0 := by simp only [hLift,(h.int_zeros hn).1,(h.int_zeros hn).2,sub_zero]
  have hg := hS n hn
  unfold rightSlopeAt at hg
  simp only [hg0,sub_zero] at hg
  have hh := (h.transform_right_difference hn).sub hg
  have he (r : ℝ) : realTransform f ((n:ℝ)+r)/r - g ((n:ℝ)+r)/r = f ((n:ℝ)+r)/r := by
    rw [hLift]
    ring
  simpa only [he,zero_sub] using hh

theorem scaled_sample_bound (h : OptimalInput f b) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    Summable (fun n : ℤ => |(n:ℝ)| * |(n:ℝ)*(f (x+n)/x)|) ∧
    (∑' n : ℤ, |(n:ℝ)| * |(n:ℝ)*(f (x+n)/x)|) ≤ 2*(f (x-1)/x) := by
  have hh := h.sample_moment hx
  have hp : 0≤f (x-1) := by
    have hz : 0 ≤ (∑' n : ℤ, sampleWeight f x n) := tsum_nonneg (fun n =>
      mul_nonneg (sq_nonneg _) (h.discarded_nn hx n))
    exact hz.trans hh.2
  let G (n : ℤ) := if n=(-1:ℤ) then f (x-1)/x else 0
  have hG : Summable G := (hasSum_ite_eq (-1:ℤ) _).summable
  have he (n : ℤ) : |(n:ℝ)| * |(n:ℝ)*(f (x+n)/x)|=sampleWeight f x n/x+G n := by
    by_cases hn : n=(-1:ℤ)
    · subst n
      have hp' : 0 ≤ f (x + (-1:ℝ)) := by simpa only [sub_eq_add_neg] using hp
      simp [G,sampleWeight,discarded,sub_eq_add_neg,abs_div,abs_of_nonneg hp',
        abs_of_pos hx.1]
    · by_cases hz : n=0
      · subst n; simp [G,sampleWeight]
      · have ht : ¬(n=(-1:ℤ) ∨ n=0) := not_or.mpr ⟨hn,hz⟩
        have hf := h.discarded_nn hx n
        rw [discarded,if_neg ht] at hf
        simp only [G,if_neg hn,add_zero,abs_mul,abs_div,abs_of_pos hx.1,
          abs_of_nonpos (neg_nonneg.mp hf),sampleWeight,discarded,if_neg ht]
        rw [←mul_assoc,←sq,sq_abs,mul_div_assoc]
  simp_rw [he]
  have hd := hh.1.div_const x
  rw [Summable.tsum_add hd hG,tsum_div_const,(hasSum_ite_eq (-1:ℤ) _).tsum_eq]
  refine ⟨hd.add hG,?_⟩
  linarith only [div_le_div_of_nonneg_right hh.2 hx.1.le]

theorem necessary_weighted_slopes (h : OptimalInput f b) {g : ℝ → ℝ}
    (hLift : g=fun t => realTransform f t-f t) {a : ℤ → ℝ}
    (hS : ∀ n : ℤ, n≠0 → rightSlopeAt g n (a n)) :
    Summable (fun n : ℤ => |(n:ℝ)*a n|) ∧
    (∑' n : ℤ, (n:ℝ)*a n)=f 0 := by
  let l := 𝓝[>] (0:ℝ)
  let u (r : ℝ) (n : ℤ) := (n:ℝ)*(f (r+n)/r)
  let v (n : ℤ) := -((n:ℝ)*a n)
  let M := 2*(|a (-1)|+1)
  have hM : 0≤M := by unfold M; positivity
  have hL (n : ℤ) : Tendsto (fun r => u r n) l (𝓝 (v n)) := by
    by_cases hn : n=0
    · subst n; simp [u,v]
    · have H := (h.f_quotient_limit hLift hS hn).const_mul (n:ℝ)
      simpa [u,v,add_comm,mul_neg] using H
  have hpos : ∀ᶠ r : ℝ in l, r∈Ioo (0:ℝ) 1 := by
    apply inter_mem self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  have hBound : ∀ᶠ r : ℝ in l, f (r-1)/r ≤ |a (-1)|+1 := by
    have H := h.f_quotient_limit hLift hS (n := -1) (by norm_num)
    have hQ : Tendsto (fun r : ℝ => f (r-1)/r) l (𝓝 (-a (-1))) := by
      simpa only [Int.cast_neg,Int.cast_one,add_comm,sub_eq_add_neg] using H
    exact (hQ.eventually (Iio_mem_nhds (by linarith [neg_le_abs (a (-1))]))).mono
      (fun _ hr => hr.le)
  have hFacts : ∀ᶠ r in l, Summable (u r) ∧
      Summable (fun n : ℤ => |(n:ℝ)| * |u r n|) ∧
      (∑' n : ℤ, |(n:ℝ)| * |u r n|) ≤ M ∧ (∑' n : ℤ, u r n)= -f 0 := by
    filter_upwards [hpos,hBound] with r hR hB
    have hsm := h.scaled_sample_bound hR
    have hA : Summable (fun n : ℤ => (n:ℝ)*f (r+n)) := by
      apply Summable.of_abs
      simpa only [abs_mul] using h.sample_abs_first hR
    have he (n : ℤ) : u r n=((n:ℝ)*f (r+n))/r := by unfold u; ring
    have hu : u r = fun n : ℤ => ((n:ℝ)*f (r+n))/r := funext he
    refine ⟨hu.symm ▸ hA.div_const _,hsm.1,?_,?_⟩
    · exact hsm.2.trans (mul_le_mul_of_nonneg_left hB (by norm_num))
    · rw [hu,tsum_div_const,h.weighted_sum hR]
      field_simp [hR.1.ne']
  have hSum := weighted_passage hM hFacts hL
  have hsum' : Summable (fun n : ℤ => (n:ℝ)*a n) := by
    simpa only [v,neg_neg] using hSum.summable.neg
  refine ⟨hsum'.abs,?_⟩
  have hR := hSum.tsum_eq
  simp only [v,tsum_neg] at hR
  linarith only [hR]

theorem no_flat_lift (h : OptimalInput f b) {g : ℝ → ℝ}
    (hLift : g=fun t => realTransform f t-f t)
    (hS : ∀ n : ℤ, n≠0 → rightSlopeAt g n 0) : False := by
  have hR := h.necessary_weighted_slopes hLift (a := fun _ => 0) hS
  simp only [mul_zero,tsum_zero] at hR
  have hh := hR.2
  have hp := h.positive_zero
  linarith

#print axioms necessary_weighted_slopes
end OptimalInput
end
end CohnElkies
