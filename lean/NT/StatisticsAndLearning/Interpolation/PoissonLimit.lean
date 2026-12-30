import NT.StatisticsAndLearning.Interpolation.Minority
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds

namespace EMC

open Filter Set Finset ProbabilityTheory Asymptotics
open scoped NNReal Topology BigOperators

noncomputable section

def poissonCurve (r : ℝ≥0) : ℝ :=
  ∑' j : ℕ, poissonPMFReal r j*minority (j+1)

theorem poisson_terms_summable (r : ℝ≥0) :
    Summable (fun j=>poissonPMFReal r j*minority (j+1)) :=
  Summable.of_nonneg_of_le
    (fun j=>mul_nonneg poissonPMFReal_nonneg (minority_nonneg _))
    (fun j=>mul_le_of_le_one_right poissonPMFReal_nonneg ((minority_le_half _).trans (by norm_num)))
    (poissonPMFRealSum r).summable

theorem log_ratio_limit :
    Tendsto (fun x : ℝ=>Real.log (1+x)/x) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have hf : HasDerivAt (fun x : ℝ=>Real.log (1+x)) 1 0 := by
    have h : HasDerivAt (fun x : ℝ=>1+x) 1 0 := (hasDerivAt_id 0).const_add 1
    have hl : HasDerivAt Real.log ((1+0:ℝ)⁻¹) (1+0) :=
      Real.hasDerivAt_log (by norm_num)
    simpa [Function.comp_def] using hl.comp 0 h
  have he : slope (fun x : ℝ=>Real.log (1+x)) 0 = fun x=>Real.log (1+x)/x := by
    funext x
    rw [slope_def_field]
    simp
  rw [←he]
  exact hf.tendsto_slope

theorem complement_pow_limit {m : ℕ→ℕ} {p : ℕ→ℝ} {r : ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hp' : ∀ᶠ n in atTop, 0<p n)
    (hr : Tendsto (fun n=>(m n:ℝ)*p n) atTop (𝓝 r)) :
    Tendsto (fun n=>(1-p n)^(m n)) atTop (𝓝 (Real.exp (-r))) := by
  have hpNeg : Tendsto (fun n=> -p n) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hp.neg,?_⟩
    exact hp'.mono (fun n hn=>by simp [hn.ne'])
  have h := log_ratio_limit.comp hpNeg
  have hLog : Tendsto (fun n=>(m n:ℝ)*Real.log (1-p n)) atTop (𝓝 (-r)) := by
    have hh := hr.neg.mul h
    simp only [Function.comp_apply,mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hp'] with n hn
    rw [show (1:ℝ)+(-p n)=1-p n by ring]
    field_simp [hn.ne']
  have he := Real.continuous_exp.continuousAt.tendsto.comp hLog
  refine he.congr' ?_
  filter_upwards [hp.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  change Real.exp ((m n:ℝ)*Real.log (1-p n))=(1-p n)^(m n)
  rw [Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hn)]

theorem binMass_limit (j : ℕ) {m : ℕ→ℕ} {p : ℕ→ℝ} {r : ℝ≥0}
    (hm : Tendsto m atTop atTop) (hp : Tendsto p atTop (𝓝 0)) (hp' : ∀ᶠ n in atTop, 0<p n)
    (hr : Tendsto (fun n=>(m n:ℝ)*p n) atTop (𝓝 (r:ℝ))) :
    Tendsto (fun n=>binMass (m n) j (p n)) atTop (𝓝 (poissonPMFReal r j)) := by
  have hA : Tendsto (fun n=>(Nat.choose (m n) j:ℝ)*(p n)^j) atTop
      (𝓝 ((r:ℝ)^j/(j.factorial:ℝ))) := by
    have hC : (fun n=>(Nat.choose (m n) j:ℝ)*(p n)^j) ~[atTop]
        (fun n=>((m n:ℝ)*p n)^j/(j.factorial:ℝ)) := by
      calc
        _ ~[atTop] (fun n=>((m n:ℝ)^j/(j.factorial:ℝ))*(p n)^j) :=
            ((isEquivalent_choose j).comp_tendsto hm).mul IsEquivalent.refl
        _ ~[atTop] _ := EventuallyEq.isEquivalent (.of_eq (by ext n; rw [mul_pow]; ring))
    exact (IsEquivalent.tendsto_nhds_iff hC).mpr ((hr.pow j).div_const _)
  have hB0 := complement_pow_limit hp hp' hr
  have hB1 : Tendsto (fun n=>((1-p n)^j)⁻¹) atTop (𝓝 1) := by
    have hh : Tendsto (fun n=>1-p n) atTop (𝓝 (1:ℝ)) := by
      simpa using (tendsto_const_nhds (x:=1)).sub hp
    simpa using (hh.pow j).inv₀ (by simp : (1:ℝ)^j≠0)
  have hB : Tendsto (fun n=>(1-p n)^(m n-j)) atTop (𝓝 (Real.exp (-(r:ℝ)))) := by
    have hh := hB0.mul hB1
    simp only [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [tendsto_atTop.1 hm j,hp.eventually (Iio_mem_nhds zero_lt_one)] with n hn hpn
    rw [pow_sub₀ _ (sub_pos.mpr hpn).ne' hn]
  have h := hA.mul hB
  unfold binMass poissonPMFReal
  convert h using 2
  ring

theorem binMass_nonneg {p : ℝ} (hp : 0≤p) (hq : p≤1) (m j : ℕ) :
    0≤binMass m j p := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
      (pow_nonneg (sub_nonneg.mpr hq) _)

theorem binMass_bound {p : ℝ} (hp : 0≤p) (hq : p≤1) (m j : ℕ) :
    binMass m j p≤((m:ℝ)*p)^j/(j.factorial:ℝ) := by
  unfold binMass
  have he : (1-p)^(m-j)≤1 := pow_le_one₀ (sub_nonneg.mpr hq) (by linarith)
  have hC : (m.choose j:ℝ)≤(m:ℝ)^j/(j.factorial:ℝ) := Nat.choose_le_pow_div j m
  calc
    _ ≤ (m.choose j:ℝ)*p^j :=
      mul_le_of_le_one_right (by positivity) he
    _ ≤ ((m:ℝ)^j/(j.factorial:ℝ))*p^j :=
      mul_le_mul_of_nonneg_right hC (pow_nonneg hp _)
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1000000 in
theorem expected_minority_limit {m : ℕ→ℕ} {p : ℕ→ℝ} {r : ℝ≥0}
    (hm : Tendsto m atTop atTop) (hp : Tendsto p atTop (𝓝 0))
    (hp' : ∀ᶠ n in atTop, 0<p n ∧ p n≤1)
    (hr : Tendsto (fun n=>(m n:ℝ)*p n) atTop (𝓝 (r:ℝ))) :
    Tendsto (fun n=>∑ j∈Finset.range (m n+1), binMass (m n) j (p n)*minority (j+1))
      atTop (𝓝 (poissonCurve r)) := by
  let R := (r:ℝ)+1
  have hR : 0<R := by positivity
  have h : Tendsto (fun n=>∑' j, binMass (m n) j (p n)*minority (j+1)) atTop
      (𝓝 (poissonCurve r)) := by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun j=>R^j/(j.factorial:ℝ))
      (f:=fun n j=>binMass (m n) j (p n)*minority (j+1))
      (g:=fun j=>poissonPMFReal r j*minority (j+1))
      (Real.summable_pow_div_factorial R)
    · intro j
      exact (binMass_limit j hm hp (hp'.mono (fun n h=>h.1)) hr).mul_const _
    · filter_upwards [hp',hr.eventually (Iio_mem_nhds (show (r:ℝ)<R by dsimp [R]; linarith))] with n hpn hn
      intro j
      rw [Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (binMass_nonneg hpn.1.le hpn.2 _ _) (minority_nonneg _))]
      calc
        _ ≤ binMass (m n) j (p n) := mul_le_of_le_one_right
          (binMass_nonneg hpn.1.le hpn.2 _ _) ((minority_le_half _).trans (by norm_num))
        _ ≤ _ := (binMass_bound hpn.1.le hpn.2 _ _).trans (by
          gcongr
          exact mul_nonneg (by positivity) hpn.1.le)
  refine h.congr (fun n=>?_ )
  refine tsum_eq_sum (s:=Finset.range (m n+1)) (fun j hj=>?_ )
  have hlt : m n<j := by simpa [Finset.mem_range] using hj
  rw [binMass,Nat.choose_eq_zero_of_lt hlt]
  simp

#print axioms expected_minority_limit
end
end EMC
