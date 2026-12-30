import NT.NetworkScience.CascadeWindows.ExteriorLimit
import NT.NetworkScience.CascadeWindows.WattsOffspring

open Finset Filter ProbabilityTheory Real unitInterval Asymptotics
open scoped Topology NNReal ENNReal Nat unitInterval BigOperators

namespace Watts

/-- The target count and edge parameter can vary jointly.  In particular,
the limit applies to the fresh pool of a finite graph exploration. -/
theorem varying_binomial_mass {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {p : ι → ℝ} {z : ℝ} (hm : Tendsto m l atTop)
    (hmp : Tendsto (fun i => (m i : ℝ) * p i) l (𝓝 z)) (k : ℕ) :
    Tendsto (fun i => ((m i).choose k : ℝ) * (p i)^k * (1-p i)^(m i-k))
      l (𝓝 (mass z k)) := by
  have hden : Tendsto (fun i => (m i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hp : Tendsto p l (𝓝 0) := by
    apply (hmp.div_atTop hden).congr'
    filter_upwards [hm.eventually_ge_atTop 1] with i hi
    have hn : (m i : ℝ) ≠ 0 := by exact_mod_cast (show m i ≠ 0 by omega)
    exact mul_div_cancel_left₀ _ hn
  have hchoose : Tendsto (fun i => ((m i).choose k : ℝ) * (p i)^k)
      l (𝓝 (z^k/k.factorial)) := by
    open Asymptotics in
    have hEq : (fun i => ((m i).choose k : ℝ) * (p i)^k) ~[l]
        (fun i => ((m i : ℝ)*p i)^k/k.factorial) := by
      calc
        _ ~[l] (fun i => ((m i : ℝ)^k/k.factorial)*(p i)^k) :=
          ((isEquivalent_choose k).comp_tendsto hm).mul IsEquivalent.refl
        _ ~[l] _ := EventuallyEq.isEquivalent (.of_eq (by ext; rw [mul_pow]; ring))
    exact (Asymptotics.IsEquivalent.tendsto_nhds_iff hEq).mpr ((hmp.pow k).div_const _)
  have hpow : Tendsto (fun i => (1-p i)^(m i-k)) l (𝓝 (Real.exp (-z))) := by
    let g (i : ι) : ℂ := ((-p i : ℝ) : ℂ)
    have hg : Tendsto g l (𝓝 0) := by
      simpa only [g, neg_zero, Complex.ofReal_zero] using hp.neg.ofReal
    have hprod : Tendsto (fun i => (m i : ℂ)*g i) l (𝓝 ((-z : ℝ) : ℂ)) := by
      simpa only [g, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg, mul_neg]
        using hmp.neg.ofReal
    have herr : (fun i => (m i : ℂ)*(Complex.log (1+g i)-g i)) =O[l]
        (fun i => ((m i : ℂ)*g i)^2 * ((m i : ℝ)⁻¹ : ℂ)) := by
      calc
        _ =O[l] (fun i => (m i : ℂ)*g i^2) :=
          (isBigO_refl _ _).mul (Complex.log_sub_self_isBigO.comp_tendsto hg)
        _ =ᶠ[l] _ := by
          filter_upwards [hm.eventually_ge_atTop 1] with i hi
          have hn : (m i : ℂ) ≠ 0 := by exact_mod_cast (show m i ≠ 0 by omega)
          push_cast
          field_simp
    have he0 : Tendsto (fun i => (m i : ℂ)*(Complex.log (1+g i)-g i)) l (𝓝 0) := by
      refine herr.trans_tendsto ?_
      have hi : Tendsto (fun i => ((m i : ℝ)⁻¹ : ℂ)) l (𝓝 0) := by
        simpa only [Complex.ofReal_zero, Function.comp_apply, Complex.ofReal_inv] using (tendsto_inv_atTop_zero.comp hden).ofReal
      simpa only [mul_zero] using (hprod.pow 2).mul hi
    have hlog : Tendsto (fun i => (m i : ℂ)*Complex.log (1+g i)) l (𝓝 ((-z : ℝ) : ℂ)) := by
      have h := hprod.add he0
      rw [add_zero] at h
      exact h.congr (fun i => by ring)
    have hfullC : Tendsto (fun i => (((1-p i)^(m i) : ℝ) : ℂ)) l
        (𝓝 ((Real.exp (-z) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]
      apply ((Complex.continuous_exp.tendsto _).comp hlog).congr'
      filter_upwards [hp.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi
      have hpos : 0 < 1-p i := by linarith only [hi]
      change Complex.exp ((m i : ℂ)*Complex.log (1+g i)) = _
      rw [Complex.exp_nat_mul,show 1+g i=((1-p i:ℝ):ℂ) by simp [g,sub_eq_add_neg],
        ← Complex.ofReal_log hpos.le, ← Complex.ofReal_exp, Real.exp_log hpos, Complex.ofReal_pow]
    have hfull : Tendsto (fun i => (1-p i)^(m i)) l (𝓝 (Real.exp (-z))) := by
      simpa only [Function.comp_apply,Complex.ofReal_re] using
        (Complex.continuous_re.tendsto _).comp hfullC
    have hinv : Tendsto (fun i => ((1-p i)^k)⁻¹) l (𝓝 (1:ℝ)) := by
      simpa using ((tendsto_const_nhds (x:= (1:ℝ))).sub hp |>.pow k |>.inv₀ (by simp))
    have h := hfull.mul hinv
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hm.eventually_ge_atTop k, hp.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with i hik hi
    rw [pow_sub₀ (1-p i) (show 1-p i ≠ 0 by linarith only [hi]) hik]
  simpa only [mass,mul_div_assoc,mul_comm (Real.exp (-z))] using hchoose.mul hpow

/-- The marked offspring mean when at most `K` fresh neighbors are accepted.
Here the one known parent contributes one to the total degree. -/
noncomputable def cappedFreshMean (L : Law) (K m : ℕ) (p : I) : ℝ :=
  ∑ k ∈ range (K+1), (testedMass p m k).toReal * (vulnerability L (k+1)*(k:ℝ))

theorem capped_freshMean_gt_uniform (L : Law) {z : ℝ} (hz : 0 ≤ z)
    (hr : 1 < response L z) :
    ∃ K : ℕ, ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
      ∃ M : ℕ, ∀ (m : ℕ) (p : I), M ≤ m → |(m:ℝ)*(p:ℝ)-z| < δ →
        1+η < cappedFreshMean L K m p := by
  obtain ⟨K,hK⟩ := ((offspringMeanTerm_summable L hz).hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show 1 < ∑' k, offspringMeanTerm L z k by
      rwa [offspringMeanTerm_sum_eq L hz]))).exists
  change 1 < ∑ k ∈ range K, offspringMeanTerm L z k at hK
  have hK' : 1 < ∑ k ∈ range (K+1), offspringMeanTerm L z k :=
    hK.trans_le (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ K))
      (fun k _ _ => offspringMeanTerm_nonneg L hz k))
  let η := ((∑ k ∈ range (K+1), offspringMeanTerm L z k)-1)/2
  have hη : 0 < η := by dsimp [η]; linarith only [hK']
  let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝 z
  let p' (i : ℕ × ℝ) : ℝ := i.2/i.1
  have hm : Tendsto (fun i : ℕ × ℝ => i.1) l atTop := tendsto_fst
  have hy : Tendsto (fun i : ℕ × ℝ => i.2) l (𝓝 z) := tendsto_snd
  have hmp : Tendsto (fun i : ℕ × ℝ => (i.1 : ℝ)*p' i) l (𝓝 z) := by
    apply hy.congr'
    filter_upwards [hm.eventually_ge_atTop 1] with i hi
    dsimp [p']
    have hn : (i.1 : ℝ) ≠ 0 := by exact_mod_cast (show i.1 ≠ 0 by omega)
    field_simp
  have hlim : Tendsto (fun i : ℕ × ℝ => ∑ k ∈ range (K+1),
      ((i.1.choose k : ℝ)*(p' i)^k*(1-p' i)^(i.1-k)) *
         (vulnerability L (k+1)*(k:ℝ))) l
      (𝓝 (∑ k ∈ range (K+1), offspringMeanTerm L z k)) :=
    tendsto_finset_sum _ (fun k _ =>
      (varying_binomial_mass hm hmp k).mul_const (vulnerability L (k+1)*(k:ℝ)))
  have hmargin : 1+η < ∑ k ∈ range (K+1), offspringMeanTerm L z k := by
    dsimp [η]; linarith only [hK']
  obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_prod_iff.mp (hlim.eventually (lt_mem_nhds hmargin))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hS
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨K,η,δ,hη,hδ,max 1 M,?_⟩
  intro m p hm hp
  have hM' : M ≤ m := (le_max_right 1 M).trans hm
  have h1 : 1 ≤ m := (le_max_left 1 M).trans hm
  have hball : (m:ℝ)*(p:ℝ) ∈ Metric.ball z δ := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hp
  have h := hST (show (m, (m:ℝ)*(p:ℝ)) ∈ S ×ˢ T from ⟨hM m hM',hδT hball⟩)
  have he : p' (m,(m:ℝ)*(p:ℝ)) = (p:ℝ) := by
    dsimp [p']
    have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    exact mul_div_cancel_left₀ _ hn
  change 1+η < ∑ k ∈ range (K+1),
    ((m.choose k:ℝ)*(p' (m,(m:ℝ)*(p:ℝ)))^k*
      (1-p' (m,(m:ℝ)*(p:ℝ)))^(m-k))*(vulnerability L (k+1)*(k:ℝ)) at h
  simpa only [cappedFreshMean,testedMass_toReal,he] using h

/-- The loss in the probability generating function due to retained fresh
children; the test produces zero children when it does not retain them. -/
noncomputable def cappedFreshDeficit (L : Law) (K m : ℕ) (p : I) (s : ℝ) : ℝ :=
  ∑ k ∈ range (K+1), (testedMass p m k).toReal *
      (vulnerability L (k+1)*(1-s^k))

theorem cappedFreshDeficit_ge (L : Law) (K m : ℕ) (p : I) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) :
    (1-s)*s^K*cappedFreshMean L K m p ≤ cappedFreshDeficit L K m p s := by
  rw [cappedFreshMean, mul_sum, cappedFreshDeficit]
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ K := by simpa using hk
  have hpow : (k:ℝ)*s^K ≤ powerSum k s := by
    calc
      _ = ∑ j ∈ range k, s^K := by simp [nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun j hj => pow_le_pow_of_le_one hs.1 hs.2
        ((Nat.le_of_lt (mem_range.mp hj)).trans hk'))
  rw [one_sub_power]
  have hb : 0 ≤ (testedMass p m k).toReal := ENNReal.toReal_nonneg
  have hv : 0 ≤ vulnerability L (k+1) := (vulnerability_bounds L (Nat.succ_pos k)).1
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  nlinarith only [mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hb hv) hs')]

/-- Formula for the queue power multiplier before removing the tested
vertex. The two blocked pools are disjoint from the fresh pool: there
are `r` other candidates and `e-r` excluded vertices. Each edge to a
candidate invalidates that candidate, and any edge into either blocked
pool disallows reproduction in this conservative test. -/
noncomputable def queueMultiplier (L : Law) (K m r e : ℕ) (p : I) (s : ℝ) : ℝ :=
  (1+(p:ℝ)*(s⁻¹-1))^r - (1-(p:ℝ))^e*cappedFreshDeficit L K m p s

theorem queueMultiplier_lt_of_supercritical (L : Law) {z : ℝ} (hz : 0 ≤ z)
    (hr : 1 < response L z) :
    ∃ K M : ℕ, ∃ δ s b : ℝ, 0 < δ ∧ 0 < s ∧ s < 1 ∧ 0 < b ∧
      ∀ (m r e : ℕ) (p : I), M ≤ m → |(m:ℝ)*(p:ℝ)-z| < δ → r ≤ e →
        (e:ℝ)*(p:ℝ) ≤ b → queueMultiplier L K m r e p s < s := by
  obtain ⟨K,η,δ,hη,hδ,M,hm⟩ := capped_freshMean_gt_uniform L hz hr
  have hc : Continuous (fun s : ℝ => s^K*(1+η)) := (continuous_id.pow K).mul_const _
  have h1 : 1 < (fun s : ℝ => s^K*(1+η)) 1 := by simpa using hη
  obtain ⟨ρ,hρ,hρball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds h1))
  let s : ℝ := 1 - min (ρ/2) (1/2)
  have hmin₀ : 0 < min (ρ/2) (1/2) := lt_min (by positivity) (by norm_num)
  have hmin₁ : min (ρ/2) (1/2) ≤ 1/2 := min_le_right _ _
  have hmin₂ : min (ρ/2) (1/2) ≤ ρ/2 := min_le_left _ _
  have hs₀ : 0 < s := by dsimp [s]; linarith only [hmin₁]
  have hs₁ : s < 1 := by dsimp [s]; linarith only [hmin₀]
  have hsBall : s ∈ Metric.ball (1:ℝ) ρ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hs₁)]
    dsimp [s]
    linarith only [hmin₂,hρ]
  have hsK : 1 < s^K*(1+η) := hρball hsBall
  let D := (1-s)*s^K*(1+η)
  let a := s⁻¹-1
  have hD : 1-s < D := by
    have h := mul_lt_mul_of_pos_left hsK (sub_pos.mpr hs₁)
    dsimp [D]
    linarith only [h]
  have ha : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr ((one_le_inv₀ hs₀).mpr hs₁.le)
  let F (b : ℝ) := Real.exp (b*a)-(1-b)*D
  have hFc : Continuous F :=
    (Real.continuous_exp.comp (continuous_id.mul_const a)).sub
      ((continuous_const.sub continuous_id).mul_const D)
  have hF₀ : F 0 < s := by
    dsimp [F]; simp only [zero_mul,exp_zero,sub_zero]
    linarith only [hD]
  obtain ⟨τ,hτ,hτball⟩ := Metric.mem_nhds_iff.mp (hFc.continuousAt.eventually (gt_mem_nhds hF₀))
  let b : ℝ := min (τ/2) (1/2)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hb₁ : b ≤ 1/2 := min_le_right _ _
  have hbτ : b ≤ τ/2 := min_le_left _ _
  have hbBall : b ∈ Metric.ball (0:ℝ) τ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hb]
    linarith only [hτ,hbτ]
  have hFb : F b < s := hτball hbBall
  refine ⟨K,M,δ,s,b,hδ,hs₀,hs₁,hb,?_⟩
  intro m r e p hM hp hre hfe
  have hp₀ : 0 ≤ (p:ℝ) := p.property.1
  have hp₁ : (p:ℝ) ≤ 1 := p.property.2
  have hpD : D ≤ cappedFreshDeficit L K m p s := by
    apply le_trans _ (cappedFreshDeficit_ge L K m p ⟨hs₀.le,hs₁.le⟩)
    exact mul_le_mul_of_nonneg_left (hm m p hM hp).le (mul_nonneg (sub_nonneg.mpr hs₁.le) (pow_nonneg hs₀.le _))
  have hF₁ : (1+(p:ℝ)*a)^r ≤ Real.exp (b*a) := by
    calc
      _ ≤ (Real.exp ((p:ℝ)*a))^r :=
        pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ((p:ℝ)*a)) _
      _ = Real.exp ((r:ℝ)*((p:ℝ)*a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hre) hp₀).trans hfe) ha)
  have hF₂ : 1-b ≤ (1-(p:ℝ))^e := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ) by linarith only [hp₁]) e
    have h' : 1-(e:ℝ)*(p:ℝ) ≤ (1-(p:ℝ))^e := by simpa only [sub_eq_add_neg,mul_neg] using h
    linarith only [h',hfe]
  have hD₀ : 0 ≤ D := (sub_nonneg.mpr hs₁.le).trans hD.le
  have hF₃ : (1-b)*D ≤ (1-(p:ℝ))^e*cappedFreshDeficit L K m p s :=
    mul_le_mul hF₂ hpD hD₀ (pow_nonneg (sub_nonneg.mpr hp₁) _)
  unfold queueMultiplier
  exact (sub_le_sub hF₁ hF₃).trans_lt hFb

/-- Exact binomial power average for the number of present edges in a
fixed edge block. This includes the inverse powers used for queue losses. -/
theorem testedMass_power_sum (p : I) (n : ℕ) (t : ℝ) :
    (∑ j ∈ range (n+1), (testedMass p n j).toReal*t^j) =
      (1+(p:ℝ)*(t-1))^n := by
  calc
    _ = ((p:ℝ)*t + (1-(p:ℝ)))^n := by
      rw [add_pow]
      apply sum_congr rfl
      intro j _
      rw [testedMass_toReal,mul_pow]
      ring
    _ = _ := by congr 1; ring

/-- The exact power average for the conservative full scan. Each
blocked pool has an independent binomial count. When both counts
are zero, the mark and capped fresh count reduce the power by the
fresh deficit. A stopped scan discards a subset of the candidates
discarded by this full scan, and so only improves a decreasing power
potential. -/
theorem queueMultiplier_eq_full_scan_average
    (L : Law) (K m r d : ℕ) (p : I) (s : ℝ) :
    queueMultiplier L K m r (r+d) p s =
      (∑ j ∈ range (r+1), ∑ h ∈ range (d+1),
        (testedMass p r j).toReal * (testedMass p d h).toReal *
          ((s⁻¹)^j - (if j=0 ∧ h=0 then cappedFreshDeficit L K m p s else 0))) := by
  classical
  let B := fun n j => (testedMass p n j).toReal
  let D := cappedFreshDeficit L K m p s
  have hsum (n : ℕ) : ∑ j ∈ range (n+1), B n j = 1 := by
    simpa [B] using testedMass_power_sum p n 1
  have hzero (n : ℕ) : B n 0 = (1-(p:ℝ))^n := by simp [B,testedMass_toReal]
  have hrow (j : ℕ) : (∑ h ∈ range (d+1), B r j * B d h *
        ((s⁻¹)^j - (if j=0 ∧ h=0 then D else 0))) =
      B r j * (s⁻¹)^j - (if j=0 then B r j * B d 0 * D else 0) := by
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · simp_rw [mul_right_comm (B r j), ← Finset.mul_sum, hsum, mul_one]
    · by_cases hj : j=0
      · simp only [hj,true_and,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true]
      · simp [hj]
  change _ = ∑ j ∈ range (r+1), ∑ h ∈ range (d+1), B r j * B d h *
    ((s⁻¹)^j - (if j=0 ∧ h=0 then D else 0))
  simp_rw [hrow, sum_sub_distrib]
  rw [show (∑ j ∈ range (r+1), B r j * (s⁻¹)^j) = (1+(p:ℝ)*(s⁻¹-1))^r from
    testedMass_power_sum p r s⁻¹]
  simp only [sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true,hzero,queueMultiplier,D,pow_add]

#print axioms varying_binomial_mass
#print axioms capped_freshMean_gt_uniform
#print axioms cappedFreshDeficit_ge
#print axioms queueMultiplier_lt_of_supercritical
#print axioms testedMass_power_sum
#print axioms queueMultiplier_eq_full_scan_average

end Watts
