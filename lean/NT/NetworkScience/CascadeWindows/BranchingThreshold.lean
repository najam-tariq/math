import NT.NetworkScience.CascadeWindows.BranchingPMF
import Mathlib

open Set Filter Finset
open scoped ENNReal Topology BigOperators

namespace Watts

noncomputable def realMass (p : PMF ℕ) (n : ℕ) : ℝ := (p n).toReal

theorem realMass_summable (p : PMF ℕ) : Summable (realMass p) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

theorem realMass_tsum (p : PMF ℕ) : ∑' i, realMass p i = 1 := by
  unfold realMass
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe]
  simp

noncomputable def clampProbability (s : ℝ) : ℝ := max 0 (min s 1)

theorem clampProbability_nonneg (s : ℝ) : 0 ≤ clampProbability s := le_max_left _ _

theorem clampProbability_le_one (s : ℝ) : clampProbability s ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem clampProbability_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    clampProbability s=s := by
  unfold clampProbability
  rw [min_eq_left hs.2,max_eq_right hs.1]

/-- A real continuous extension of the generating function on [0,1]. -/
noncomputable def pgfReal (p : PMF ℕ) (s : ℝ) : ℝ :=
  ∑' k, realMass p k*(clampProbability s)^k

theorem pgfReal_summable (p : PMF ℕ) (s : ℝ) :
    Summable (fun k => realMass p k*(clampProbability s)^k) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (clampProbability_nonneg s) _))
    (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (pow_le_one₀ (clampProbability_nonneg s) (clampProbability_le_one s))) (realMass_summable p)

theorem pgfReal_continuous (p : PMF ℕ) : Continuous (pgfReal p) := by
  have hc : Continuous clampProbability := continuous_const.max (continuous_id.min continuous_const)
  refine continuous_tsum (fun k => continuous_const.mul (hc.pow k)) (realMass_summable p) ?_
  intro k x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ realMass p k from ENNReal.toReal_nonneg)
    (pow_nonneg (clampProbability_nonneg x) _))]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg
    (pow_le_one₀ (clampProbability_nonneg x) (clampProbability_le_one x))

theorem pgfReal_mono (p : PMF ℕ) : Monotone (pgfReal p) := by
  intro x y hxy
  apply Summable.tsum_le_tsum _ (pgfReal_summable p x) (pgfReal_summable p y)
  intro k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (clampProbability_nonneg x)
    (max_le_max_left _ (min_le_min_right _ hxy)) _) ENNReal.toReal_nonneg

theorem pgfReal_eq_ofReal (p : PMF ℕ) {s : ℝ} (hs : s∈ Set.Icc 0 1) :
    pgfReal p s = (pgf p (ENNReal.ofReal s)).toReal := by
  unfold pgfReal pgf pmfAvg realMass
  simp only [clampProbability_of_mem hs]
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (p.apply_ne_top k)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.1]

theorem dieByReal_step (p : PMF ℕ) (n : ℕ) :
    (dieBy p (n+1)).toReal=pgfReal p (dieBy p n).toReal := by
  have hn := dieBy_le_one p n
  have htop : dieBy p n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hn
  have hs : (dieBy p n).toReal∈ Set.Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hn⟩
  rw [pgfReal_eq_ofReal p hs,ENNReal.ofReal_toReal htop,dieBy_succ]

noncomputable def extinctionLimit (p : PMF ℕ) : ℝ := ⨆ n : ℕ, (dieBy p n).toReal

theorem dieByReal_bdd (p : PMF ℕ) : BddAbove (range fun n => (dieBy p n).toReal) := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,rfl⟩
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dieBy_le_one p n)

theorem extinctionLimit_mem (p : PMF ℕ) : extinctionLimit p ∈ Set.Icc (0:ℝ) 1 := by
  change 0 ≤ (⨆ n, (dieBy p n).toReal) ∧ (⨆ n, (dieBy p n).toReal) ≤ 1
  refine ⟨ENNReal.toReal_nonneg.trans (le_ciSup (dieByReal_bdd p) 0),ciSup_le ?_⟩
  intro n
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dieBy_le_one p n)

theorem dieBy_tends (p : PMF ℕ) :
    Tendsto (fun n => (dieBy p n).toReal) atTop (𝓝 (extinctionLimit p)) :=
  tendsto_atTop_ciSup (fun _ b hab =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (dieBy_le_one p b))
      (dieBy_mono p hab)) (dieByReal_bdd p)

theorem extinctionLimit_fixed (p : PMF ℕ) :
    pgfReal p (extinctionLimit p)=extinctionLimit p := by
  have hG := ((pgfReal_continuous p).continuousAt (x:=extinctionLimit p)).tendsto.comp
    (dieBy_tends p)
  have hN : Tendsto (fun n => (dieBy p (n+1)).toReal) atTop (𝓝 (extinctionLimit p)) :=
    (dieBy_tends p).comp (tendsto_add_atTop_nat 1)
  simp_rw [dieByReal_step] at hN
  exact tendsto_nhds_unique hG hN

theorem extinctionLimit_le_of_superfixed (p : PMF ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hfixed : pgfReal p s ≤ s) : extinctionLimit p ≤ s := by
  apply ciSup_le
  intro n
  induction n with
  | zero => simpa using hs
  | succ n ih => rw [dieByReal_step]; exact ((pgfReal_mono p) ih).trans hfixed

def powerSum (k : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range k, s^j

theorem powerSum_bounds {s : ℝ} (hs : s∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    0 ≤ powerSum k s ∧ powerSum k s ≤ k := by
  refine ⟨sum_nonneg (fun _ _ => pow_nonneg hs.1 _),?_⟩
  calc
    powerSum k s ≤ ∑ j ∈ range k, (1:ℝ) :=
      sum_le_sum fun j _ => pow_le_one₀ hs.1 hs.2
    _ = k := by simp

theorem one_sub_power (k : ℕ) (s : ℝ) : 1-s^k=(1-s)*powerSum k s := by
  induction k with
  | zero => simp [powerSum]
  | succ n ih =>
    rw [powerSum,Finset.sum_range_succ,pow_succ]
    change 1-s^n*s=(1-s)*(powerSum n s+s^n)
    linear_combination ih

noncomputable def realMean (p : PMF ℕ) : ℝ := ∑' k, realMass p k * (k:ℝ)

theorem effectiveMean_summable (p : PMF ℕ)
    (hp : Summable fun k => realMass p k * (k:ℝ)) {s : ℝ} (hs : s∈ Set.Icc (0:ℝ) 1) :
    Summable (fun k => realMass p k*powerSum k s) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (powerSum_bounds hs k).1)
    (fun k => mul_le_mul_of_nonneg_left (powerSum_bounds hs k).2 ENNReal.toReal_nonneg) hp

theorem pgfReal_deficit (p : PMF ℕ) {s : ℝ} (hs : s∈ Set.Icc (0:ℝ) 1) :
    1-pgfReal p s = (1-s)*(∑' k, realMass p k*powerSum k s) := by
  unfold pgfReal
  have hS := pgfReal_summable p s
  simp only [clampProbability_of_mem hs] at hS ⊢
  calc
    1 - (∑' k, realMass p k*s^k) =
        (∑' k, realMass p k) - (∑' k, realMass p k*s^k) := by rw [realMass_tsum]
    _ = ∑' k, (realMass p k - realMass p k*s^k) := ((realMass_summable p).tsum_sub hS).symm
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [show realMass p k-realMass p k*s^k=realMass p k*(1-s^k) by ring,one_sub_power]
      ring

/-- A subcritical finite-mean branching population dies out almost surely. -/
theorem subcritical_extinction (p : PMF ℕ) (hp : Summable fun k => realMass p k * (k:ℝ))
    (hmean : realMean p<1) : extinctionLimit p=1 := by
  let q := extinctionLimit p
  have hq := extinctionLimit_mem p
  change q∈ Set.Icc (0:ℝ) 1 at hq
  by_contra hn
  have hlt : q<1 := lt_of_le_of_ne hq.2 hn
  have hs : (∑' k, realMass p k*powerSum k q) ≤ realMean p :=
    (effectiveMean_summable p hp hq).tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (powerSum_bounds hq k).2 ENNReal.toReal_nonneg) hp
  have he := pgfReal_deficit p hq
  have hfixed : pgfReal p q=q := extinctionLimit_fixed p
  rw [hfixed] at he
  have hh : (∑' k, realMass p k*powerSum k q)=1 := by
    apply (mul_right_inj' (sub_pos.mpr hlt).ne').mp
    rw [mul_one,← he]
  linarith only [hs,hh,hmean]

/-- A supercritical finite-mean population survives with positive
probability. A finite prefix of the first moment already proves this. -/
theorem supercritical_survival (p : PMF ℕ) (hp : Summable fun k => realMass p k * (k:ℝ))
    (hmean : 1 < realMean p) : extinctionLimit p<1 := by
  obtain ⟨N,hN⟩ := (hp.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hmean)).exists
  change 1 < ∑ k ∈ range N, realMass p k*(k:ℝ) at hN
  let f := fun s => ∑ k ∈ range N, realMass p k*powerSum k s
  have hc : Continuous f := continuous_finset_sum _ (fun k _ =>
    continuous_const.mul (continuous_finset_sum _ (fun j _ => continuous_id.pow j)))
  have h1 : 1 < f 1 := by
    simpa [f,powerSum] using hN
  have hnear : {s : ℝ | 1 < f s} ∈ 𝓝 (1:ℝ) := hc.continuousAt.eventually (lt_mem_nhds h1)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let s := 1-min (d/2) (1/2)
  have hmin₀ : 0 < min (d/2) (1/2) := lt_min (by positivity) (by norm_num)
  have hmin₁ : min (d/2) (1/2) ≤ 1/2 := min_le_right _ _
  have hmin₂ : min (d/2) (1/2) ≤ d/2 := min_le_left _ _
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith only [hmin₁]
  have hs₁ : s<1 := by dsimp [s]; linarith only [hmin₀]
  have hsf : 1 < f s := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hs₁)]
    dsimp [s]
    linarith only [hmin₂,hd]
  have hs : s∈ Set.Icc (0:ℝ) 1 := ⟨hs₀,hs₁.le⟩
  have hsum : f s ≤ ∑' k, realMass p k*powerSum k s :=
    (effectiveMean_summable p hp hs).sum_le_tsum _
      (fun k _ => mul_nonneg ENNReal.toReal_nonneg (powerSum_bounds hs k).1)
  have hmul := mul_lt_mul_of_pos_left (hsf.trans_le hsum) (sub_pos.mpr hs₁)
  rw [mul_one,← pgfReal_deficit p hs] at hmul
  exact (extinctionLimit_le_of_superfixed p hs₀ (by linarith only [hmul])).trans_lt hs₁

#print axioms subcritical_extinction
#print axioms supercritical_survival

end Watts
