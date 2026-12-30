import NT.StatisticsAndLearning.AdaBoost.Boundary
import NT.StatisticsAndLearning.AdaBoost.Empirical

open Finset Filter Set
open scoped Topology BigOperators

namespace Breiman

noncomputable def atPhase (s : Label) (k : ℕ) (i : Item) : ℝ :=
  (match group i with
   | none => spectator k
   | some j => orderedMass s (localError k) (middle k) j)/(groupSize (group i) : ℝ)

theorem atPhase_actual (k : ℕ) : atPhase (phase k) k = localWeights k := by
  funext i
  unfold atPhase localWeights
  cases h : group i <;> simp [windowMass,activeMass,h]

theorem atPhase_tendsto (s : Label) (i : Item) :
    Tendsto (fun k : ℕ => atPhase s k i) atTop (𝓝 (limitLocal s i)) := by
  unfold atPhase limitLocal
  cases h : group i with
  | none =>
    simpa only [h,limitMass,zero_div] using spectator_tendsto.div_const (groupSize none : ℝ)
  | some g =>
    have hc : Tendsto (fun _ : ℕ => ((1/2 : ℝ)/(groupSize (some g) : ℝ))) atTop
        (𝓝 ((1/2 : ℝ)/(groupSize (some g) : ℝ))) := tendsto_const_nhds
    rcases label_cases s g with h₀ | h₁ | h₂
    · simpa only [h,h₀,limitMass,orderedMass_zero] using error_tendsto.div_const (groupSize (some s) : ℝ)
    · simpa only [h,h₁,limitMass,orderedMass_one] using middle_tendsto.div_const (groupSize (some (s+1)) : ℝ)
    · simpa only [h,h₂,limitMass,orderedMass_two] using hc

abbrev PhaseParams := Label × Label × Bool × Bool

noncomputable def fixedPair (q : PhaseParams) (k : ℕ) (x : Training) : ℝ :=
  atPhase q.1 (k+q.2.2.1.toNat) x.1 * atPhase q.2.1 (k+q.2.2.2.toNat) x.2

theorem fixedPair_tendsto (q : PhaseParams) :
    Tendsto (fixedPair q) atTop (𝓝 (limitState q.1 q.2.1)) :=
  tendsto_pi_nhds.2 fun i =>
    ((atPhase_tendsto q.1 i.1).comp (tendsto_add_atTop_nat q.2.2.1.toNat)).mul
      ((atPhase_tendsto q.2.1 i.2).comp (tendsto_add_atTop_nat q.2.2.2.toNat))

noncomputable def phasePair (n : ℕ) : Label × Label :=
  let k := n/2
  if n%2=0 then (phase k,phase k)
  else if tag (spectator k) then (phase (k+1),phase k) else (phase k,phase (k+1))

noncomputable def ideal (n : ℕ) := limitState (phasePair n).1 (phasePair n).2

theorem ideal_even (k : ℕ) : ideal (2*k) = limitState (phase k) (phase k) := by
  have h : (2*k)%2=0 := by omega
  have h' : (2*k)/2=k := by omega
  simp [ideal,phasePair,h,h']

theorem ideal_odd (k : ℕ) :
    ideal (2*k+1) = if tag (spectator k) then limitState (phase (k+1)) (phase k)
      else limitState (phase k) (phase (k+1)) := by
  have h : (2*k+1)%2=1 := by omega
  have h' : (2*k+1)/2=k := by omega
  cases ht : tag (spectator k) <;> simp [ideal,phasePair,h,h',ht]

theorem test_approximation (f : (Training → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => f (trajectory n) - f (ideal n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq (q : PhaseParams) : ∀ᶠ k in atTop, dist (f (fixedPair q k)) (f (limitState q.1 q.2.1)) < ε :=
    Metric.tendsto_nhds.mp (hf.continuousAt.tendsto.comp (fixedPair_tendsto q)) ε hε
  have hAll : ∀ᶠ k in atTop, ∀ q : PhaseParams,
      dist (f (fixedPair q k)) (f (limitState q.1 q.2.1)) < ε := by
    simpa only [Set.mem_univ,true_implies] using
      (eventually_all_finite (Set.finite_univ : (univ : Set PhaseParams).Finite)).2 (fun q _ => hq q)
  have hhalf : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [hhalf.eventually hAll] with n hn
  obtain he | ho : n = 2*(n/2) ∨ n=2*(n/2)+1 := by omega
  · let k := n/2
    have hx := hn (phase k,phase k,false,false)
    have hpair : fixedPair (phase k,phase k,false,false) k = joint k k := by
      funext x
      change atPhase (phase k) k x.1 * atPhase (phase k) k x.2 = _
      rw [atPhase_actual]
      rfl
    rw [hpair] at hx
    rw [he,trajectory_even,ideal_even]
    simpa only [Real.dist_eq,sub_zero] using hx
  · let k := n/2
    rw [ho,trajectory_odd,ideal_odd]
    by_cases h : tag (spectator (n/2)) = true
    · have hx := hn (phase (k+1),phase k,true,false)
      have hpair : fixedPair (phase (k+1),phase k,true,false) k = joint (k+1) k := by
        funext x
        change atPhase (phase (k+1)) (k+1) x.1 * atPhase (phase k) k x.2 = _
        rw [atPhase_actual,atPhase_actual]
        rfl
      rw [hpair] at hx
      simpa only [h,if_true,Real.dist_eq,sub_zero] using hx
    · have hx := hn (phase k,phase (k+1),false,true)
      have hpair : fixedPair (phase k,phase (k+1),false,true) k = joint k (k+1) := by
        funext x
        change atPhase (phase k) k x.1 * atPhase (phase (k+1)) (k+1) x.2 = _
        rw [atPhase_actual,atPhase_actual]
        rfl
      rw [hpair] at hx
      simpa only [if_neg h,Real.dist_eq,sub_zero] using hx

theorem phase_test_average_error (f : (Training → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹*(∑ t ∈ range n, f (trajectory t)) -
      (n : ℝ)⁻¹*(∑ t ∈ range n, f (ideal t))) atTop (𝓝 0) := by
  simpa only [sum_sub_distrib,mul_sub] using (test_approximation f hf).cesaro

#print axioms phase_test_average_error

end Breiman
