import NT.DynamicalSystems.BasinCrisis.DominatedCenterGraph
import NT.DynamicalSystems.BasinCrisis.WeakVaryingCharts

namespace BasinCrisis

open Set Function Filter Real MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction

noncomputable section

variable {X Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The ordered center product along a physical orbit. -/
def centerBlockProduct (F : X→X) (A : X→Z→L[ℝ] Z) : ℕ→X→Z→L[ℝ] Z
  | 0 => fun _ => ContinuousLinearMap.id ℝ Z
  | n+1 => fun x => (A ((F^[n]) x)).comp (centerBlockProduct F A n x)

theorem centerBlockProduct_split (F : X→X) (A : X→Z→L[ℝ] Z) (i j : ℕ) (x : X) :
    centerBlockProduct F A (i+j) x =
      (centerBlockProduct F A j ((F^[i]) x)).comp (centerBlockProduct F A i x) := by
  induction j with
  | zero => simp [centerBlockProduct]
  | succ j ih =>
    rw [Nat.add_succ]
    simp only [centerBlockProduct]
    rw [ih,ContinuousLinearMap.comp_assoc]
    have hOrbit : (F^[i+j]) x=(F^[j]) ((F^[i]) x) := by
      rw [Nat.add_comm i j,Function.iterate_add_apply]
    rw [hOrbit]

/-- Every finite center product depends continuously on the map,
the derivative field, and the starting point. -/
theorem centerBlockProduct_continuous [TopologicalSpace X] [LocallyCompactSpace X] (n : ℕ) :
    Continuous (fun w : (C(X,X) × C(X,Z→L[ℝ] Z))×X => centerBlockProduct w.1.1 w.1.2 n w.2) := by
  have hOrbit (m : ℕ) :
      Continuous (fun w : (C(X,X) × C(X,Z→L[ℝ] Z))×X => ((w.1.1 : X→X)^[m]) w.2) := by
    induction m with
    | zero => exact continuous_snd
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact (continuous_fst.comp continuous_fst).eval ih
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [centerBlockProduct]
    exact ((continuous_snd.comp continuous_fst).eval (hOrbit n)).clm_comp ih

theorem centerForwardBlock_norm_sub (c : Z) (d : Z→L[ℝ] Z) (s : Z→L[ℝ] ℝ) :
    ‖centerForwardBlock c d s-d‖≤‖s‖*‖c‖ := by
  rw [centerForwardBlock,add_sub_cancel_left]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun v => ?_)
  rw [ContinuousLinearMap.smulRight_apply,norm_smul]
  exact (mul_le_mul_of_nonneg_right (s.le_opNorm v) (norm_nonneg c)).trans_eq (by ring)

/-- This is the derivative identity that identifies the
continuous graph with the actual center dynamics. -/
theorem center_graph_action (D : (ℝ×Z)→L[ℝ] (ℝ×Z))
    (a : ℝ) (b : Z→L[ℝ] ℝ) (c : Z) (d : Z→L[ℝ] Z)
    (hD : ∀ x : ℝ×Z, D x=(a*x.1+b x.2,x.1 • c+d x.2))
    (s s' : Z→L[ℝ] ℝ)
    (h : a • s+b=s'.comp (centerForwardBlock c d s)) (v : Z) :
    D (s v,v)=(s' (centerForwardBlock c d s v),centerForwardBlock c d s v) := by
  rw [hD]
  apply Prod.ext
  · have H := congrArg (fun q : Z→L[ℝ] ℝ => q v) h
    simpa only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply] using H
  · simp only [centerForwardBlock,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _

theorem centerBlockProduct_lower {r : ℝ} (hr : 0≤r) (F : X→X) (A : X→Z→L[ℝ] Z)
    (hA : ∀ x v, r*‖v‖≤‖A x v‖) (n : ℕ) (x : X) (v : Z) :
    r^n*‖v‖≤‖centerBlockProduct F A n x v‖ := by
  induction n with
  | zero => simp [centerBlockProduct]
  | succ n ih =>
    rw [centerBlockProduct,ContinuousLinearMap.comp_apply,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr).trans (hA _ _)

/-- A positive lower cutoff gives a continuous finite-block log
observable even on the ambient space of fields. The cutoff is
inoperative whenever the product has the stated lower bound. -/
def centerBlockLog (r : ℝ) (F : X→X) (A : X→Z→L[ℝ] Z) (n : ℕ) (x : X) : ℝ :=
  Real.log (max (r^n) ‖centerBlockProduct F A n x‖)/(n:ℝ)

theorem centerBlockLog_continuous [TopologicalSpace X] [LocallyCompactSpace X]
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Continuous (fun w : (C(X,X) × C(X,Z→L[ℝ] Z))×X => centerBlockLog r w.1.1 w.1.2 n w.2) := by
  unfold centerBlockLog
  exact ((continuous_const.max (centerBlockProduct_continuous n).norm).log
    (fun _ => ((pow_pos hr n).trans_le (le_max_left _ _)).ne')).div_const (n:ℝ)

theorem centerBlockLog_continuous_in_point [TopologicalSpace X] [LocallyCompactSpace X]
    (F : C(X,X)) (A : C(X,Z→L[ℝ] Z)) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Continuous (centerBlockLog r F A n) := by
  have hProd (j : ℕ) : Continuous (centerBlockProduct F A j) := by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      exact (A.continuous.comp (F.continuous.iterate j)).clm_comp ih
  unfold centerBlockLog
  exact ((continuous_const.max (hProd n).norm).log
    (fun _ => ((pow_pos hr n).trans_le (le_max_left _ _)).ne')).div_const (n:ℝ)

set_option maxHeartbeats 650000 in
theorem centerBlock_integral_varying {I : Type*}
    [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter I} {Fs : I→C(X,X)} {F₀ : C(X,X)} {As : I→C(X,Z→L[ℝ] Z)} {A₀ : C(X,Z→L[ℝ] Z)}
    {ms : I→ProbabilityMeasure X} {m₀ : ProbabilityMeasure X}
    (hF : Tendsto Fs l (𝓝 F₀)) (hA : Tendsto As l (𝓝 A₀)) (hm : Tendsto ms l (𝓝 m₀))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Tendsto (fun i => ∫ x, centerBlockLog r (Fs i) (As i) n x ∂(ms i : Measure X)) l
      (𝓝 (∫ x, centerBlockLog r F₀ A₀ n x ∂(m₀ : Measure X))) := by
  let P := C(X,X)×C(X,Z→L[ℝ] Z)
  let g (w : P×X) : ℝ := centerBlockLog r w.1.1 w.1.2 n w.2
  have hC : Continuous g := centerBlockLog_continuous r hr n
  let f (p : P) : C(X,ℝ) := ⟨fun x => g (p,x),hC.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry f
    exact hC
  have hfs : Tendsto (fun i => f (Fs i,As i)) l (𝓝 (f (F₀,A₀))) :=
    hf.continuousAt.tendsto.comp (hF.prodMk_nhds hA)
  exact integral_continuousMap_weak_tendsto hfs hm

#print axioms centerBlockProduct_split
#print axioms center_graph_action
#print axioms centerBlock_integral_varying

end
end BasinCrisis
