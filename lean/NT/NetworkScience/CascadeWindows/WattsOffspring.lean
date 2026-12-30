import NT.NetworkScience.CascadeWindows.Poisson
import NT.NetworkScience.CascadeWindows.BranchingThreshold

open ProbabilityTheory Finset Filter Real
open scoped ENNReal NNReal Topology Nat BigOperators

namespace Watts

/-- The mark law at the endpoint of a followed edge. If the excess
degree is k, the total degree is k+1, so the mark is a Bernoulli
draw with the exact Watts vulnerability at k+1. -/
noncomputable def vulnerabilityNN (L : Law) (k : ℕ) : ℝ≥0 :=
  ⟨vulnerability L (k+1),(vulnerability_bounds L (Nat.succ_pos k)).1⟩

theorem vulnerabilityNN_le_one (L : Law) (k : ℕ) : vulnerabilityNN L k ≤ 1 :=
  (vulnerability_bounds L (Nat.succ_pos k)).2

noncomputable def retainedOffspring (L : Law) (k : ℕ) : PMF ℕ :=
  (PMF.bernoulli (vulnerabilityNN L k) (vulnerabilityNN_le_one L k)).map
    (fun b => if b then k else 0)

/-- The Poisson followed-edge law with its degree-dependent mark.
A non-vulnerable endpoint contributes no offspring. -/
noncomputable def wattsOffspring (L : Law) (z : ℝ≥0) : PMF ℕ :=
  (poissonPMF z).bind (retainedOffspring L)

theorem retained_mean (L : Law) (k : ℕ) :
    pmfAvg (retainedOffspring L k) (fun n => (n:ℝ≥0∞)) =
      ↑(vulnerabilityNN L k) * (k:ℝ≥0∞) := by
  rw [retainedOffspring,pmfAvg_map,pmfAvg,tsum_fintype]
  simp

theorem poisson_mass (z : ℝ≥0) (k : ℕ) :
    poissonPMF z k = ENNReal.ofReal (mass z k) := by
  rw [mass_eq_poisson z.coe_nonneg]
  exact (poissonPMFReal_ofReal_eq_poissonPMF z k).symm

theorem poisson_realMass (z : ℝ≥0) (k : ℕ) :
    realMass (poissonPMF z) k = mass z k := by
  rw [realMass,poisson_mass,ENNReal.toReal_ofReal (mass_nonneg z.coe_nonneg _)]

/-- Poisson size-biasing shifts the degree exactly by one:
(k+1) times the mass at k+1 equals z times the mass at k. -/
theorem poisson_size_bias (z : ℝ) (k : ℕ) :
    ((k+1 : ℕ):ℝ)*mass z (k+1) = z*mass z k := by
  unfold mass
  rw [Nat.factorial_succ k,Nat.cast_mul,pow_succ]
  field_simp [show ((k+1 : ℕ):ℝ) ≠ 0 by positivity,
    show (k ! : ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_ne_zero k)]

noncomputable def offspringMeanTerm (L : Law) (z : ℝ) (k : ℕ) : ℝ :=
  mass z k*(vulnerability L (k+1)*(k:ℝ))

theorem offspringMeanTerm_nonneg (L : Law) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    0 ≤ offspringMeanTerm L z k := by
  unfold offspringMeanTerm
  exact mul_nonneg (mass_nonneg hz _) (mul_nonneg
    (vulnerability_bounds L (Nat.succ_pos k)).1 (Nat.cast_nonneg _))

theorem offspringMeanTerm_summable (L : Law) {z : ℝ} (hz : 0 ≤ z) :
    Summable (offspringMeanTerm L z) :=
  Summable.of_nonneg_of_le (offspringMeanTerm_nonneg L hz) (fun k => by
    unfold offspringMeanTerm
    calc
      _ ≤ mass z k*(1*(k:ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (vulnerability_bounds L (Nat.succ_pos k)).2 (Nat.cast_nonneg _))
        (mass_nonneg hz _)
      _ = _ := by ring) (mean_summable z)

theorem offspringMeanTerm_sum_eq (L : Law) {z : ℝ} (hz : 0 ≤ z) :
    (∑' k, offspringMeanTerm L z k) = response L z := by
  rw [(offspringMeanTerm_summable L hz).tsum_eq_zero_add]
  simp only [offspringMeanTerm,Nat.cast_zero,mul_zero,zero_add]
  have he k : mass z (k+1)*(vulnerability L (k+1+1)*((k+1 : ℕ):ℝ)) =
      (z*exp (-z))*(vulnerability L (k+2)*(z^k/(k ! : ℝ))) := by
    rw [show mass z (k+1)*(vulnerability L (k+1+1)*((k+1 : ℕ):ℝ)) =
      (((k+1 : ℕ):ℝ)*mass z (k+1))*vulnerability L (k+2) by ring,
      poisson_size_bias,mass]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  unfold response expSeries
  congr 1

theorem watts_offspring_ennreal_mean (L : Law) (z : ℝ≥0) :
    pmfAvg (wattsOffspring L z) (fun k => (k:ℝ≥0∞)) =
      ENNReal.ofReal (response L z) := by
  rw [wattsOffspring,pmfAvg_bind]
  rw [← offspringMeanTerm_sum_eq L z.coe_nonneg,
    ENNReal.ofReal_tsum_of_nonneg (offspringMeanTerm_nonneg L z.coe_nonneg)
      (offspringMeanTerm_summable L z.coe_nonneg)]
  rw [pmfAvg]
  apply tsum_congr
  intro k
  rw [retained_mean,poisson_mass]
  unfold offspringMeanTerm
  rw [ENNReal.ofReal_mul (mass_nonneg z.coe_nonneg _),
    ENNReal.ofReal_mul (vulnerability_bounds L (Nat.succ_pos k)).1,ENNReal.ofReal_natCast]
  have hv : ENNReal.ofReal (vulnerability L (k+1)) = (vulnerabilityNN L k : ℝ≥0∞) :=
    by
      change ENNReal.ofReal ((vulnerabilityNN L k : ℝ≥0) : ℝ) = _
      simp
  rw [hv]

/-- The finite mean of the actual marked Poisson offspring law is the
normalized response in Watts's Eq. (5). -/
theorem watts_offspring_mean (L : Law) (z : ℝ≥0) :
    Summable (fun k => realMass (wattsOffspring L z) k*(k:ℝ)) ∧
      realMean (wattsOffspring L z)=response L z := by
  let p := wattsOffspring L z
  let a := fun k : ℕ => p k*(k:ℝ≥0∞)
  have he : (∑' k, a k)=ENNReal.ofReal (response L z) := watts_offspring_ennreal_mean L z
  have hnon : 0 ≤ response L z := by
    rw [← offspringMeanTerm_sum_eq L z.coe_nonneg]
    exact tsum_nonneg (offspringMeanTerm_nonneg L z.coe_nonneg)
  have hfin : (∑' k, a k) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  have h : ∀ k, a k ≠ ⊤ := fun k =>
    ENNReal.mul_ne_top (p.apply_ne_top _) (ENNReal.natCast_ne_top _)
  have ha := ENNReal.summable_toReal hfin
  simp only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast] at ha
  refine ⟨ha,?_⟩
  have hh := ENNReal.tsum_toReal_eq h
  rw [he,ENNReal.toReal_ofReal hnon] at hh
  simpa only [a,ENNReal.toReal_mul,ENNReal.toReal_natCast,realMean,realMass] using hh.symm

theorem poisson_pgf_real (z : ℝ≥0) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    pgfReal (poissonPMF z) s = exp ((z:ℝ)*(s-1)) := by
  unfold pgfReal
  simp_rw [clampProbability_of_mem hs,poisson_realMass,mass,mul_assoc,
    show ∀ k : ℕ, ((z:ℝ)^k/(k ! : ℝ))*s^k = ((z:ℝ)*s)^k/(k ! : ℝ) from
      fun k => by rw [mul_pow]; ring]
  rw [tsum_mul_left]
  have he : (∑' k : ℕ, ((z:ℝ)*s)^k/(k ! : ℝ)) = exp ((z:ℝ)*s) := by
    simpa [expSeries] using expSeries_one (((z:ℝ)*s))
  rw [he,← exp_add]
  congr 1
  ring

/-- Probability limit for the seed's vacant descendant generation
in the marked Poisson tree experiment. This does not assume a coupling
to finite Erdős–Rényi neighborhoods. -/
theorem watts_seed_empty_limit (L : Law) (z : ℝ≥0) :
    let p := wattsOffspring L z
    let q := extinctionLimit p
    Tendsto (fun n => (seedPopulation (poissonPMF z) p n 0).toReal) atTop
      (𝓝 (exp ((z:ℝ)*(q-1)))) := by
  dsimp
  let p := wattsOffspring L z
  have h := ((pgfReal_continuous (poissonPMF z)).continuousAt
    (x:=extinctionLimit p)).tendsto.comp (dieBy_tends p)
  rw [poisson_pgf_real z (extinctionLimit_mem p)] at h
  apply h.congr
  intro n
  have hn := dieBy_le_one p n
  have hf : dieBy p n≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hn
  have hs : (dieBy p n).toReal ∈ Set.Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hn⟩
  change pgfReal (poissonPMF z) (dieBy p n).toReal = _
  rw [empty_seed_generation,pgfReal_eq_ofReal _ hs,ENNReal.ofReal_toReal hf]

theorem watts_tree_threshold (L : Law) (z : ℝ≥0) (hz : 0 < (z:ℝ)) :
    let q := extinctionLimit (wattsOffspring L z)
    (response L z<1 → q=1 ∧ exp ((z:ℝ)*(q-1))=1) ∧
    (1 < response L z → q<1 ∧ exp ((z:ℝ)*(q-1))<1) := by
  obtain ⟨hs,he⟩ := watts_offspring_mean L z
  dsimp
  constructor
  · intro h
    have hq := subcritical_extinction (wattsOffspring L z) hs (he ▸ h)
    exact ⟨hq,by rw [hq,sub_self,mul_zero,exp_zero]⟩
  · intro h
    have hq := supercritical_survival (wattsOffspring L z) hs (he ▸ h)
    exact ⟨hq,Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hz (sub_neg.mpr hq))⟩

#print axioms watts_offspring_mean
#print axioms watts_seed_empty_limit
#print axioms watts_tree_threshold

end Watts
