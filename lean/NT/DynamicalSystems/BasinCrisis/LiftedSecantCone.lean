import NT.DynamicalSystems.BasinCrisis.LiftedJacobianComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace BasinCrisis

open Real Set Function MeasureTheory
open scoped Topology BasinCrisis

noncomputable section

def liftSegment (x y : LiftState) (t : ℝ) : LiftState :=
  x+t • (y-x)

def averagedLiftDerivative (L : LiftState→LiftState) (x y : LiftState) : LiftOperator :=
  ∫ t in (0:ℝ)..1, fderiv ℝ L (liftSegment x y t)

private theorem liftSegment_continuous (x y : LiftState) : Continuous (liftSegment x y) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem liftSegment_mem {S : Set LiftState} (hS : Convex ℝ S) {x y : LiftState}
    (hx : x∈S) (hy : y∈S) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : liftSegment x y t∈S := by
  have h := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert h using 1
  unfold liftSegment
  rw [smul_sub,sub_smul,one_smul]
  abel

def LiftedConeOperator (D : LiftOperator) (Λ A B : ℝ) : Prop :=
  (∀ v : CenterVector, ‖v‖ ≤ 1 →
    Λ ≤ (D (1,v)).1 ∧ ‖(D (1,v)).2‖ ≤ (D (1,v)).1) ∧
  (∀ v : CenterVector, ‖(D (0,v)).1‖ ≤ A*‖v‖ ∧ ‖(D (0,v)).2‖ ≤ B*‖v‖)

theorem averagedLiftDerivative_secant {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    (x y : LiftState) : averagedLiftDerivative L x y (y-x)=L y-L x := by
  have hD : Differentiable ℝ L := hL.differentiable (by norm_num)
  have hC : Continuous (fun t => fderiv ℝ L (liftSegment x y t)) :=
    (hL.continuous_fderiv (by norm_num)).comp (liftSegment_continuous x y)
  unfold averagedLiftDerivative
  rw [ContinuousLinearMap.intervalIntegral_apply (hC.intervalIntegrable 0 1)]
  have hCurve (t : ℝ) : HasDerivAt (liftSegment x y) (y-x) t := by
    simpa only [liftSegment,id_eq,one_smul] using
      (((hasDerivAt_id t).smul_const (y-x)).const_add x)
  have hDer (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (L ∘ liftSegment x y) (fderiv ℝ L (liftSegment x y t) (y-x)) t :=
    (hD _).hasFDerivAt.comp_hasDerivAt t (hCurve t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
    ((hC.clm_apply continuous_const).intervalIntegrable 0 1)
  have he : x+(y-x)=y := by abel
  simpa only [Function.comp_def,liftSegment,one_smul,zero_smul,add_zero,he] using h

set_option maxHeartbeats 1200000 in
/-- Averaging the derivative over a straight segment preserves
the expanding cone inequalities, including the two lower
blocks. Its distance from the starting derivative is bounded
by the segment length times the Hessian bound. -/
theorem averagedLiftDerivative_cone {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {S : Set LiftState} (hS : Convex ℝ S) {Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L S Λ A B H)
    {x y : LiftState} (hx : x∈S) (hy : y∈S) :
    LiftedConeOperator (averagedLiftDerivative L x y) Λ A B ∧
    ‖averagedLiftDerivative L x y-fderiv ℝ L x‖≤H*‖y-x‖ := by
  let V (t : ℝ) := fderiv ℝ L (liftSegment x y t)
  have hV : Continuous V := (hL.continuous_fderiv (by norm_num)).comp (liftSegment_continuous x y)
  let D := averagedLiftDerivative L x y
  have hF (v : LiftState) : (D v).1=(∫ t in (0:ℝ)..1, (V t v).1) := by
    change ((∫ t in (0:ℝ)..1, V t) v).1=_
    rw [ContinuousLinearMap.intervalIntegral_apply (hV.intervalIntegrable 0 1)]
    exact ((ContinuousLinearMap.fst ℝ ℝ CenterVector).intervalIntegral_comp_comm
      ((hV.clm_apply continuous_const).intervalIntegrable 0 1)).symm
  have hZ (v : LiftState) : (D v).2=(∫ t in (0:ℝ)..1, (V t v).2) := by
    change ((∫ t in (0:ℝ)..1, V t) v).2=_
    rw [ContinuousLinearMap.intervalIntegral_apply (hV.intervalIntegrable 0 1)]
    exact ((ContinuousLinearMap.snd ℝ ℝ CenterVector).intervalIntegral_comp_comm
      ((hV.clm_apply continuous_const).intervalIntegrable 0 1)).symm
  have h01 : (0:ℝ)≤1 := zero_le_one
  have hc {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : liftSegment x y t∈S := liftSegment_mem hS hx hy ht
  have hiF (v : LiftState) : IntervalIntegrable (fun t => (V t v).1) volume 0 1 :=
    ((hV.clm_apply continuous_const).fst).intervalIntegrable 0 1
  have hiZ (v : LiftState) : IntervalIntegrable (fun t => ‖(V t v).2‖) volume 0 1 :=
    ((hV.clm_apply continuous_const).snd.norm).intervalIntegrable 0 1
  have hInt (c : ℝ) : (∫ _ in (0:ℝ)..1, c)=c := by simp
  refine ⟨⟨fun v hv => ⟨?_,?_⟩,fun v => ⟨?_,?_⟩⟩,?_⟩
  · rw [hF,←hInt Λ]
    exact intervalIntegral.integral_mono_on h01 intervalIntegrable_const (hiF _)
      (fun t ht => hJet.expansion _ (hc ht) v hv)
  · rw [hZ,hF]
    exact (intervalIntegral.norm_integral_le_integral_norm h01).trans
      (intervalIntegral.integral_mono_on h01 (hiZ _) (hiF _)
        (fun t ht => hJet.cone _ (hc ht) v hv))
  · rw [hF]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun t => (V t (0,v)).1) (C:=A*‖v‖) (fun t ht => by
        rw [uIoc_of_le h01] at ht
        exact hJet.horizontalCross _ (hc (Ioc_subset_Icc_self ht)) v)
    simpa only [sub_zero,abs_one,mul_one] using h
  · rw [hZ]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun t => (V t (0,v)).2) (C:=B*‖v‖) (fun t ht => by
        rw [uIoc_of_le h01] at ht
        exact hJet.centerBlock _ (hc (Ioc_subset_Icc_self ht)) v)
    simpa only [sub_zero,abs_one,mul_one] using h
  · have hD' : Differentiable ℝ (fderiv ℝ L) :=
      (hL.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
    have hPt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖V t-fderiv ℝ L x‖≤H*‖y-x‖ := by
      have hg := hS.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hD' q)
        (fun q hq => hJet.hessian q hq) hx (hc ht)
      change ‖V t-fderiv ℝ L x‖≤H*‖liftSegment x y t-x‖ at hg
      rw [liftSegment,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))) hJet.hessian_nonneg)
    have hM : averagedLiftDerivative L x y-fderiv ℝ L x=(∫ t in (0:ℝ)..1, V t-fderiv ℝ L x) := by
      rw [intervalIntegral.integral_sub (hV.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,one_smul]
      rfl
    rw [hM]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun t => V t-fderiv ℝ L x) (C:=H*‖y-x‖) (fun t ht => by
        rw [uIoc_of_le h01] at ht
        exact hPt t (Ioc_subset_Icc_self ht))
    simpa only [sub_zero,abs_one,mul_one] using h

theorem averagedLiftDerivative_norm_le {L : LiftState→LiftState}
    {S : Set LiftState} (hS : Convex ℝ S) {x y : LiftState} (hx : x∈S) (hy : y∈S)
    {M : ℝ} (hM : ∀ z∈S, ‖fderiv ℝ L z‖≤M) :
    ‖averagedLiftDerivative L x y‖≤M := by
  unfold averagedLiftDerivative
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (f:=fun t => fderiv ℝ L (liftSegment x y t)) (C:=M) (fun t ht => by
      rw [uIoc_of_le (zero_le_one : (0:ℝ)≤1)] at ht
      exact hM _ (liftSegment_mem hS hx hy (Ioc_subset_Icc_self ht)))
  simpa only [sub_zero,abs_one,mul_one] using h

#print axioms averagedLiftDerivative_secant
#print axioms averagedLiftDerivative_cone
#print axioms averagedLiftDerivative_norm_le

end
end BasinCrisis
