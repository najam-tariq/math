import NT.MultilinearAlgebra.RealEigenvectors.ProjectiveConvergence
import Mathlib.Topology.Instances.Matrix

open Filter Set MvPolynomial Matrix
open scoped Topology BigOperators

namespace Qi.RealConstruction

abbrev JetIndex := Fin 3 × Fin 2
abbrev JetVector := JetIndex → ℝ
abbrev JetMatrix := Matrix JetIndex JetIndex ℝ

def evenOrders : Filter ℕ := atTop ⊓ 𝓟 {m | Even m}

theorem eventually_evenOrders {P : ℕ → Prop} :
    (∀ᶠ m in evenOrders, P m) ↔ ∀ᶠ m : ℕ in atTop, Even m → P m :=
  Filter.eventually_inf_principal

noncomputable def jets (f : R3 → ℝ) : JetVector := fun a => jet f a.1 a.2

theorem planePoint_ne_zero (i : Fin 3) : planePoint i ≠ 0 := by
  intro e
  have h := planePoint_unit i
  simp [e,dot] at h

theorem jets_eq_fderiv {f : R3 → ℝ} (a : JetIndex) (hf : DifferentiableAt ℝ f (planePoint a.1)) :
    jets f a = fderiv ℝ f (planePoint a.1) (tangent a.1 a.2) := by
  let v := tangent a.1 a.2
  let x := planePoint a.1
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hd.comp_hasDerivAt 0 hl).deriv

theorem jets_tendsto {g : R3 → ℝ} (d : RationalChartData g) :
    Tendsto (fun m => jets (approximation d.U d.V m)) evenOrders (𝓝 (jets g)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [eventually_evenOrders]
  let x := planePoint a.1
  let v := tangent a.1 a.2
  let δ := ε/(‖v‖+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hx := planePoint_ne_zero a.1
  have ht := fermatApproximation_uniform_c2_on_compact d (s := {x}) isCompact_singleton
    (by simpa [eq_comm] using hx) 0 hδ
  filter_upwards [ht] with m hm hmEven
  let A := approximation d.U d.V m
  have hd : DifferentiableAt ℝ A x :=
    (smooth_approximation d.U d.V hmEven hx).differentiableAt (by norm_num)
  have hg := (d.smooth x hx).differentiableAt (by norm_num)
  have hbound : ‖fderiv ℝ (fun y => g y-A y) x‖ < δ := by
    have h := hm hmEven x (mem_singleton x) 1 (by decide)
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using h
  change dist (jets A a) (jets g a) < ε
  rw [Real.dist_eq,abs_sub_comm,jets_eq_fderiv a hg,jets_eq_fderiv a hd]
  change |fderiv ℝ g x v-fderiv ℝ A x v| < ε
  rw [← ContinuousLinearMap.sub_apply,← fderiv_fun_sub hg hd,← Real.norm_eq_abs]
  have hv : ‖fderiv ℝ (fun y => g y-A y) x v‖ ≤ ‖fderiv ℝ (fun y => g y-A y) x‖*‖v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  refine hv.trans_lt ?_
  have hl := mul_le_mul_of_nonneg_right hbound.le (norm_nonneg v)
  have hr : δ*‖v‖ < ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  exact hl.trans_lt hr

theorem reference_jet_limit :
    Tendsto (fun m => jets (referenceApproximation m)) evenOrders (𝓝 (0 : JetVector)) := by
  have h := jets_tendsto referenceChartData
  have hz : jets transportedScore=0 := funext fun a => transportedScore_jet_zero a.1 a.2
  rw [hz] at h
  exact h

noncomputable def jetMatrix (m : ℕ) : JetMatrix :=
  Matrix.of fun a b => jets (interpolationApproximation b.1 b.2 m) a

theorem jetMatrix_limit : Tendsto jetMatrix evenOrders (𝓝 (1 : JetMatrix)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  have hl := (tendsto_pi_nhds.mp (jets_tendsto (interpolationChartData b.1 b.2))) a
  have he : jets (interpolation b.1 (tangent b.1 b.2)) a=(1 : JetMatrix) a b := by
    rw [jets,interpolation_jet,Matrix.one_apply]
    have hab : (a.1 = b.1 ∧ b.2 = a.2) ↔ a=b := by
      rw [Prod.ext_iff]
      exact and_congr_right fun _ => eq_comm
    simp only [hab]
  rw [he] at hl
  exact hl

theorem jetMatrix_det_ne_zero : ∀ᶠ m in evenOrders, (jetMatrix m).det ≠ 0 := by
  have h := continuous_id.matrix_det.continuousAt.tendsto.comp jetMatrix_limit
  have h' : Tendsto (fun m => (jetMatrix m).det) evenOrders (𝓝 (1:ℝ)) := by
    simpa [Function.comp_def] using h
  exact h'.eventually_ne one_ne_zero

/-- The exact inverse-matrix correction in the archived construction. -/
noncomputable def jetCorrection (m : ℕ) : JetVector :=
  (jetMatrix m)⁻¹ *ᵥ jets (referenceApproximation m)

theorem jetCorrection_tendsto : Tendsto jetCorrection evenOrders (𝓝 (0 : JetVector)) := by
  have hc : ContinuousAt (Inv.inv : JetMatrix → JetMatrix) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    change ContinuousAt (fun x : ℝ => Ring.inverse x) 1
    simpa only [Ring.inverse_eq_inv] using
      (continuousAt_inv₀ (show (1:ℝ) ≠ 0 by norm_num))
  have hI : Tendsto (fun m => (jetMatrix m)⁻¹) evenOrders (𝓝 (1 : JetMatrix)) := by
    simpa [Function.comp_def] using hc.tendsto.comp jetMatrix_limit
  have he : Continuous (fun z : JetMatrix × JetVector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  simpa [jetCorrection,Function.comp_def] using
    he.continuousAt.tendsto.comp (hI.prodMk_nhds reference_jet_limit)

noncomputable def referenceNumerator (m : ℕ) : Poly3 :=
  approximationNumerator referenceChartData.U referenceChartData.V m

noncomputable def correctionNumerator (a : JetIndex) (m : ℕ) : Poly3 :=
  approximationNumerator (interpolationChartData a.1 a.2).U
    (interpolationChartData a.1 a.2).V m

noncomputable def correctedNumerator (m : ℕ) : Poly3 :=
  referenceNumerator m-∑ a : JetIndex, C (jetCorrection m a)*correctionNumerator a m

noncomputable def correctedQuotient (m : ℕ) (x : R3) : ℝ :=
  eval x (correctedNumerator m)/approximationDenominator m x

theorem correctedQuotient_eq (m : ℕ) (x : R3) :
    correctedQuotient m x=referenceApproximation m x-
      ∑ a : JetIndex, jetCorrection m a * interpolationApproximation a.1 a.2 m x := by
  simp only [correctedQuotient,correctedNumerator,referenceNumerator,correctionNumerator,
    referenceApproximation,interpolationApproximation,approximation,map_sub,map_sum,map_mul,
    eval_C,sub_div,Finset.sum_div,mul_div_assoc]
  rfl

theorem correctedNumerator_homogeneous :
    ∀ᶠ m : ℕ in atTop, (correctedNumerator m).IsHomogeneous m := by
  have ev (U V : (i : Fin 3) → ChartPolynomial i) :
      ∀ᶠ m : ℕ in atTop, (approximationNumerator U V m).IsHomogeneous m := by
    obtain ⟨N,hN⟩ := approximationNumerator_homogeneous U V
    exact (eventually_ge_atTop N).mono fun _ hm => hN _ hm
  have hi := Filter.eventually_all.2 fun a : JetIndex =>
    ev (interpolationChartData a.1 a.2).U (interpolationChartData a.1 a.2).V
  filter_upwards [ev referenceChartData.U referenceChartData.V,hi] with m hf hg
  exact hf.sub (IsHomogeneous.sum _ _ _ fun a _ => (hg a).C_mul _)

theorem correctedQuotient_jets_zero {m : ℕ} (hm : Even m) (hM : (jetMatrix m).det ≠ 0) :
    jets (correctedQuotient m)=0 := by
  funext a
  let x := planePoint a.1
  let v := tangent a.1 a.2
  let θ := fun t : ℝ => x+t • v
  have hx := planePoint_ne_zero a.1
  have hθ : DifferentiableAt ℝ θ 0 := by dsimp [θ]; fun_prop
  have hg (b : JetIndex) : DifferentiableAt ℝ (interpolationApproximation b.1 b.2 m ∘ θ) 0 := by
    refine DifferentiableAt.comp 0 ?_ hθ
    change DifferentiableAt ℝ (approximation (interpolationChartData b.1 b.2).U
      (interpolationChartData b.1 b.2).V m) (θ 0)
    apply (smooth_approximation _ _ hm (by simpa [θ] using hx)).differentiableAt (by norm_num)
  have hf : DifferentiableAt ℝ (referenceApproximation m ∘ θ) 0 := by
    refine DifferentiableAt.comp 0 ?_ hθ
    change DifferentiableAt ℝ (approximation referenceChartData.U referenceChartData.V m) (θ 0)
    apply (smooth_approximation _ _ hm (by simpa [θ] using hx)).differentiableAt (by norm_num)
  have hsum : DifferentiableAt ℝ (fun t => ∑ b : JetIndex,
      jetCorrection m b * (interpolationApproximation b.1 b.2 m ∘ θ) t) 0 :=
    DifferentiableAt.fun_sum fun b _ => (hg b).const_mul _
  change deriv (fun t : ℝ => correctedQuotient m (θ t)) 0=0
  simp_rw [correctedQuotient_eq]
  change deriv (fun t => (referenceApproximation m ∘ θ) t - ∑ b : JetIndex,
    jetCorrection m b * (interpolationApproximation b.1 b.2 m ∘ θ) t) 0 = 0
  rw [deriv_fun_sub hf hsum,deriv_fun_sum (fun b _ => (hg b).const_mul _)]
  simp_rw [deriv_const_mul_field]
  have h : jetMatrix m *ᵥ jetCorrection m = jets (referenceApproximation m) := by
    rw [jetCorrection,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),one_mulVec]
  change jets (referenceApproximation m) a - ∑ b : JetIndex,
    jetCorrection m b * jets (interpolationApproximation b.1 b.2 m) a = 0
  have he : (∑ b : JetIndex, jetCorrection m b * jets (interpolationApproximation b.1 b.2 m) a)
      = (jetMatrix m *ᵥ jetCorrection m) a := by
    change _ = ∑ b : JetIndex, jets (interpolationApproximation b.1 b.2 m) a * jetCorrection m b
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  rw [he,h,sub_self]

#print axioms jetMatrix_det_ne_zero
#print axioms jetCorrection_tendsto
#print axioms correctedNumerator_homogeneous
#print axioms correctedQuotient_jets_zero

end Qi.RealConstruction
