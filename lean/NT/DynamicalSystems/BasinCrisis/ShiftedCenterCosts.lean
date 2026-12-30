import NT.DynamicalSystems.BasinCrisis.SlidingBlockBound
import NT.DynamicalSystems.BasinCrisis.PlaqueContractionSeed

namespace BasinCrisis

open Function Set Real Finset Filter MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction

noncomputable section

theorem signed_sliding_block_bound {X : Type*} (T : X→X)
    (a : ℕ→X→ℝ) {ell C : ℝ} (hC : 0≤C)
    (hLo : ∀ (n : ℕ) x, (n:ℝ)*ell≤a n x) (hHi : ∀ (n : ℕ) x, a n x≤(n:ℝ)*(ell+C))
    (hSub : ∀ i j x, a (i+j) x≤a i x+a j ((T^[i]) x))
    {q : ℕ} (hq : 0<q) (n : ℕ) (x : X) :
    a n x≤birkhoffSum T (fun y => a q y/(q:ℝ)) n x+2*C*(q:ℝ) := by
  let B (n : ℕ) (x : X) := a n x-(n:ℝ)*ell
  have hB₀ (n : ℕ) (x : X) : 0≤B n x := sub_nonneg.mpr (hLo n x)
  have hB₁ (n : ℕ) (x : X) : B n x≤C*(n:ℝ) := by
    dsimp [B]
    nlinarith only [hHi n x]
  have hB₂ (i j : ℕ) (x : X) : B (i+j) x≤B i x+B j ((T^[i]) x) := by
    dsimp [B]
    rw [Nat.cast_add,add_mul]
    linarith only [hSub i j x]
  have hq' : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq : (0:ℝ)<q).ne'
  have hEq : birkhoffSum T (B q) n x/(q:ℝ)=
      birkhoffSum T (fun y => a q y/(q:ℝ)) n x-(n:ℝ)*ell := by
    change (∑ k ∈ range n, (a q ((T^[k]) x)-(q:ℝ)*ell))/(q:ℝ)=_
    rw [sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_div]
    have h₁ : (∑ k ∈ range n, a q ((T^[k]) x))/(q:ℝ)=
        birkhoffSum T (fun y => a q y/(q:ℝ)) n x := by
      simp only [birkhoffSum,div_eq_mul_inv,Finset.sum_mul]
    rw [h₁,show (n:ℝ)*((q:ℝ)*ell)/(q:ℝ)=(n:ℝ)*ell by field_simp]
  have hb := sliding_block_bound T B hC hB₀ hB₁ hB₂ hq n x
  rw [hEq] at hb
  dsimp [B] at hb
  linarith only [hb]

theorem birkhoff_prefix_linear_error {X : Type*} (T : X→X) (g : X→ℝ) (x : X)
    {mean tol : ℝ} (ht : 0<tol)
    (hAvg : Tendsto (fun n : ℕ => birkhoffAverage ℝ T g n x) atTop (𝓝 mean)) :
    ∃ M : ℝ, 0≤M ∧ ∀ n : ℕ, |birkhoffSum T g n x-(n:ℝ)*mean|≤M+tol*(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.1 hAvg) tol ht)
  let E (n : ℕ) := |birkhoffSum T g n x-(n:ℝ)*mean|
  let M := ∑ i ∈ range (N+1), E i
  have hM : 0≤M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M,hM,fun n => ?_⟩
  change E n≤M+tol*(n:ℝ)
  by_cases hn : n≤N
  · have hh : E n≤M := single_le_sum (fun _ _ => abs_nonneg _) (mem_range.2 (by omega : n<N+1))
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have h := hN n (by omega)
    rw [Real.dist_eq,real_birkhoffAverage_eq_div,
      show birkhoffSum T g n x/(n:ℝ)-mean=(birkhoffSum T g n x-(n:ℝ)*mean)/(n:ℝ) by
        field_simp,abs_div,abs_of_pos hn'] at h
    exact ((div_lt_iff₀ hn').mp h).le.trans (le_add_of_nonneg_left hM)

set_option maxHeartbeats 1100000 in
/-- At a generic orbit, a negative mean of a single continuous
block cost controls every shifted segment. The arbitrarily small
linear loss in the start time comes from subtracting two prefix sums. -/
theorem shifted_cost_bound_of_rate
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : C(X,X)) (a : ℕ→X→ℝ) (ha : ∀ n, Continuous (a n))
    (μ : ProbabilityMeasure X) (hE : Ergodic T (μ : Measure X))
    {ell C rate gamma tol : ℝ} (hC : 0≤C)
    (hLo : ∀ (n : ℕ) x, (n:ℝ)*ell≤a n x) (hHi : ∀ (n : ℕ) x, a n x≤(n:ℝ)*(ell+C))
    (hSub : ∀ i j x, a (i+j) x≤a i x+a j ((T^[i]) x))
    (hTol : 0<tol) (hTol' : tol≤gamma) (hRate : rate < -2*gamma)
    (hLim : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => a n x/(n:ℝ)) atTop (𝓝 rate)) :
    ∀ᵐ x ∂(μ : Measure X), ∃ M : ℝ, 0≤M ∧
      ∀ j n : ℕ, a n ((T^[j]) x)≤M+2*tol*(j:ℝ)-gamma*(n:ℝ) := by
  let u (n : ℕ) (x : X) := a n x/(n:ℝ)
  let B := max |ell| |ell+C|
  have hBound (n : ℕ) (x : X) : ‖u n x‖≤B := by
    by_cases hn : n=0
    · simp only [u,hn,Nat.cast_zero,div_zero,norm_zero]
      exact (abs_nonneg ell).trans (le_max_left _ _)
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_,?_⟩
    · have hh : ell≤u n x := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hLo n x)
      exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le ell).trans hh)
    · exact ((div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hHi n x)).trans
        ((le_abs_self _).trans (le_max_right _ _))
  have hMean : Tendsto (fun n => ∫ x, u n x ∂(μ : Measure X)) atTop (𝓝 rate) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=(μ : Measure X)) (F:=u)
      (f:=fun _ => rate) (fun _ => B) (fun n => ((ha n).div_const (n:ℝ)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ (hBound n)) hLim
    simpa only [integral_const,probReal_univ,one_smul] using h
  obtain ⟨q,hBelow,hq⟩ := ((hMean.eventually (gt_mem_nhds hRate)).and (eventually_gt_atTop (0:ℕ))).exists
  let mean := ∫ x, u q x ∂(μ : Measure X)
  have hm : mean < -2*gamma := hBelow
  have hAvg := ergodic_bounded_plaque_average hE ((ha q).div_const (q:ℝ)).measurable
    (fun x => by simpa only [Real.norm_eq_abs] using hBound q x)
  filter_upwards [hAvg] with x hx
  obtain ⟨D,hD,hPref⟩ := birkhoff_prefix_linear_error T (u q) x hTol hx
  refine ⟨2*D+2*C*(q:ℝ),by positivity,fun j n => ?_⟩
  have hj := (abs_le.mp (hPref j)).1
  have hjn := (abs_le.mp (hPref (j+n))).2
  have hSum := birkhoffSum_add T (u q) j n x
  have hLocal := signed_sliding_block_bound T a hC hLo hHi hSub hq n ((T^[j]) x)
  change a n ((T^[j]) x)≤birkhoffSum T (u q) n ((T^[j]) x)+2*C*(q:ℝ) at hLocal
  have hN : (0:ℝ)≤n := Nat.cast_nonneg n
  have hRateN : (mean+tol)*(n:ℝ)≤ -gamma*(n:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hm,hTol']) hN
  rw [Nat.cast_add] at hjn
  linarith only [hj,hjn,hSum,hLocal,hRateN]

#print axioms signed_sliding_block_bound
#print axioms birkhoff_prefix_linear_error
#print axioms shifted_cost_bound_of_rate

end
end BasinCrisis
