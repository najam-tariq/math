import NT.DynamicalSystems.BasinCrisis.CenterBlockProducts
import NT.DynamicalSystems.BasinCrisis.BoundedSubadditiveErgodic

namespace BasinCrisis

open Set Function Filter Real MeasureTheory
open scoped Topology

noncomputable section

variable {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z]

theorem centerBlockProduct_norm_bounds
    (F : X→X) (A : X→Z→L[ℝ] Z) {r M : ℝ} (hr : 0≤r) (hM : 0≤M)
    (hA : ∀ x v, r*‖v‖≤‖A x v‖) (hU : ∀ x, ‖A x‖≤M) (n : ℕ) (x : X) :
    r^n≤‖centerBlockProduct F A n x‖ ∧ ‖centerBlockProduct F A n x‖≤M^n := by
  constructor
  · obtain ⟨v,hv⟩ := exists_ne (0:Z)
    have h := (centerBlockProduct_lower hr F A hA n x v).trans
      ((centerBlockProduct F A n x).le_opNorm v)
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)
  · induction n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [centerBlockProduct,pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hU _) ih (norm_nonneg _) hM)

set_option maxHeartbeats 1000000 in
/-- For an ergodic center cocycle with uniformly positive lower
and finite upper one-step bounds, a negative mean of one finite
block forces a negative almost-sure center rate. -/
theorem center_rate_le_block_integral
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (F : C(X,X)) (A : C(X,Z→L[ℝ] Z))
    (μ : ProbabilityMeasure X) (hE : Ergodic F (μ : Measure X))
    {r M : ℝ} (hr : 0 < r) (hr1 : r≤1) (hM : 1≤M)
    (hA : ∀ x v, r*‖v‖≤‖A x v‖) (hU : ∀ x, ‖A x‖≤M)
    (N : ℕ) (hN : 0 < N) :
    ∃ rate : ℝ, rate ≤ (∫ x, centerBlockLog r F A N x ∂(μ : Measure X)) ∧
      ∀ᵐ x ∂(μ : Measure X),
        Tendsto (fun n => Real.log ‖centerBlockProduct F A n x‖/(n:ℝ)) atTop (𝓝 rate) := by
  let a (n : ℕ) (x : X) := Real.log ‖centerBlockProduct F A n x‖
  let b (n : ℕ) (x : X) := a n x-(n:ℝ)*log r
  let K := log M-log r
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hK : 0≤K := sub_nonneg.mpr (log_le_log hr (hr1.trans hM))
  have hBounds (n : ℕ) (x : X) := centerBlockProduct_norm_bounds F A hr.le hM₀.le hA hU n x
  have hp (n : ℕ) (x : X) : 0 < ‖centerBlockProduct F A n x‖ := (pow_pos hr n).trans_le (hBounds n x).1
  have hC (n : ℕ) : Continuous (a n) := by
    have hMap : Continuous (fun x : X => ((F,A),x)) := continuous_const.prodMk continuous_id
    have H : Continuous (centerBlockProduct F A n) :=
      (centerBlockProduct_continuous (X:=X) (Z:=Z) n).comp hMap
    exact H.norm.log (fun x => (hp n x).ne')
  have hL (n : ℕ) (x : X) : (n:ℝ)*log r≤a n x := by
    rw [←log_pow]
    exact log_le_log (pow_pos hr n) (hBounds n x).1
  have hUp (n : ℕ) (x : X) : a n x≤(n:ℝ)*log M := by
    rw [←log_pow]
    exact log_le_log (hp n x) (hBounds n x).2
  have hSub (i j : ℕ) (x : X) : a (i+j) x≤a i x+a j ((F^[i]) x) := by
    unfold a
    rw [centerBlockProduct_split,add_comm,←log_mul (hp j _).ne' (hp i _).ne']
    exact log_le_log (by rw [←centerBlockProduct_split]; exact hp _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)
  have hBmeas (n : ℕ) : Measurable (b n) := ((hC n).sub continuous_const).measurable
  have hB₀ (n : ℕ) (x : X) : 0≤b n x := sub_nonneg.mpr (hL n x)
  have hBU (n : ℕ) (x : X) : b n x≤K*(n:ℝ) := by
    dsimp only [b,K]
    linarith only [hUp n x]
  have hBsub (i j : ℕ) (x : X) : b (i+j) x≤b i x+b j ((F^[i]) x) := by
    dsimp only [b]
    rw [Nat.cast_add,add_mul]
    linarith only [hSub i j x]
  obtain ⟨l,hl,hLim⟩ := BasinSubadditive.normalizedCost_ae_tendsto_of_ergodic hE
    b hBmeas hK hB₀ hBU hBsub
  let rate := l+log r
  have hRate : ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => a n x/(n:ℝ)) atTop (𝓝 rate) := by
    filter_upwards [hLim] with x hx
    have H := hx.add_const (log r)
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    dsimp only [BasinSubadditive.normalizedCost,b]
    field_simp
    <;> ring
  have hai (n : ℕ) : Integrable (a n) (μ : Measure X) :=
    integrableOn_univ.mp ((hC n).continuousOn.integrableOn_compact isCompact_univ)
  have hBoundAbs (n : ℕ) (x : X) : ‖a n x/(n:ℝ)‖ ≤ max |log r| |log M| := by
    by_cases hn : n=0
    · simp only [hn,Nat.cast_zero,div_zero,norm_zero]
      exact le_max_of_le_left (abs_nonneg _)
    · have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.norm_eq_abs]
      refine abs_le.mpr ⟨?_,?_⟩
      · have h : log r≤a n x/(n:ℝ) := (le_div_iff₀ hp').mpr (by simpa only [mul_comm] using hL n x)
        exact (neg_le_neg (le_max_left |log r| |log M|)).trans ((neg_abs_le (log r)).trans h)
      · exact ((div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hUp n x)).trans
          ((le_abs_self _).trans (le_max_right _ _))
  have hMean : Tendsto (fun n => ∫ x, a n x/(n:ℝ) ∂(μ : Measure X)) atTop (𝓝 rate) := by
    have H := tendsto_integral_of_dominated_convergence (μ:=(μ : Measure X))
      (F:=fun n x => a n x/(n:ℝ)) (f:=fun _ => rate) (fun _ => max |log r| |log M|)
      (fun n => ((hC n).div_const (n:ℝ)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hBoundAbs n)) hRate
    simpa only [integral_const,probReal_univ,one_smul] using H
  have hSum (j : ℕ) : (∫ x, a (j*N) x ∂(μ : Measure X))≤(j:ℝ)*(∫ x, a N x ∂(μ : Measure X)) := by
    induction j with
    | zero =>
      have h0 (x : X) : a 0 x=0 := le_antisymm (by simpa using hUp 0 x) (by simpa using hL 0 x)
      simp [h0]
    | succ j ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      have hp' := hE.toMeasurePreserving.iterate (j*N)
      have hInt := integral_mono (hai (j*N+N)) ((hai (j*N)).add (hp'.integrable_comp_of_integrable (hai N)))
        (fun x => hSub (j*N) N x)
      change (∫ x, a (j*N+N) x ∂(μ : Measure X))≤∫ x, a (j*N) x+a N ((F^[j*N]) x) ∂(μ : Measure X) at hInt
      have hIi : Integrable (fun x : X => a N ((F^[j*N]) x)) (μ : Measure X) :=
        hp'.integrable_comp_of_integrable (hai N)
      rw [integral_add (hai (j*N)) hIi] at hInt
      have hMap := integral_map (μ:=(μ : Measure X)) hp'.measurable.aemeasurable
        (f:=a N) (hC N).aestronglyMeasurable
      rw [hp'.map_eq] at hMap
      rw [←hMap] at hInt
      exact hInt.trans (add_le_add ih le_rfl)
  have hIndex : Tendsto (fun j : ℕ => j*N) atTop atTop :=
    tendsto_atTop_mono (fun j => by change j≤j*N; exact Nat.le_mul_of_pos_right j hN) tendsto_id
  have hBoundMean : rate≤(∫ x, a N x ∂(μ : Measure X))/(N:ℝ) := by
    apply le_of_tendsto (hMean.comp hIndex)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
    have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    change (∫ x, a (j*N) x / ((j*N:ℕ):ℝ) ∂(μ : Measure X))≤_
    rw [integral_div,Nat.cast_mul]
    apply (div_le_iff₀ (mul_pos hj' hN')).mpr
    convert hSum j using 1
    field_simp
    <;> ring
  refine ⟨rate,hBoundMean.trans_eq ?_,hRate⟩
  rw [←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    unfold centerBlockLog a
    rw [max_eq_right (hBounds N x).1]

#print axioms centerBlockProduct_norm_bounds
#print axioms center_rate_le_block_integral

end
end BasinCrisis
