import Witness.LanfordWienerColumns

namespace FeigenbaumTangency

open Set Finset
open scoped BigOperators NNReal
noncomputable section

/-- The actual renormalization in the same weighted coefficient chart
as the validated Newton map. -/
def lanfordWeightedReturn (p : WienerCoeffs) : WienerCoeffs :=
  lanfordWeight (lanfordWienerReturn (lanfordUnweight p))

def wienerZeroPrepend (f : WienerCoeffs) : WienerCoeffs :=
  wienerOf (fun n => n.casesOn 0 f) (by
    rw [←summable_nat_add_iff 1]
    exact wiener_abs_summable f)

@[simp] theorem wienerZeroPrepend_zero (f : WienerCoeffs) : wienerZeroPrepend f 0=0 := rfl
@[simp] theorem wienerZeroPrepend_succ (f : WienerCoeffs) (n : ℕ) : wienerZeroPrepend f (n+1)=f n := rfl
@[simp] theorem wienerTail_zeroPrepend (f : WienerCoeffs) : wienerTail (wienerZeroPrepend f)=f := by
  apply lp.ext; funext n; rfl

@[simp] theorem wienerZeroPrepend_norm (f : WienerCoeffs) : ‖wienerZeroPrepend f‖=‖f‖ := by
  rw [wiener_norm_tail_eq (wienerZeroPrepend f),wiener_norm_eq f]
  simp only [wienerZeroPrepend_zero,abs_zero,wienerZeroPrepend_succ,zero_add]

def wienerZeroPrependCLM : WienerCoeffs →L[ℝ] WienerCoeffs :=
  let P : WienerCoeffs →ₗ[ℝ] WienerCoeffs :=
    { toFun := wienerZeroPrepend
      map_add' := fun f g => by
        apply lp.ext; funext n
        change wienerZeroPrepend (f+g) n=(wienerZeroPrepend f+wienerZeroPrepend g) n
        rw [lp.coeFn_add,Pi.add_apply]
        cases n <;> simp only [wienerZeroPrepend_zero,wienerZeroPrepend_succ,zero_add]
        rfl
      map_smul' := fun c f => by
        apply lp.ext; funext n
        cases n <;> simp [lp.coeFn_smul,Pi.smul_apply] }
  P.mkContinuous 1 (fun f => by change ‖wienerZeroPrepend f‖≤1*‖f‖; simp)

@[simp] theorem wienerZeroPrependCLM_apply (f : WienerCoeffs) :
    wienerZeroPrependCLM f=wienerZeroPrepend f := rfl

@[simp] theorem wienerZeroPrepend_monomial (n : ℕ) (x : ℝ) :
    wienerZeroPrepend (wienerMonomial n x)=wienerMonomial (n+1) x := by
  apply lp.ext; funext m
  cases m with
  | zero => simp [wienerMonomial_apply]
  | succ m => simp [wienerMonomial_apply]

theorem wiener_head_add_tail (p : WienerCoeffs) :
    wienerMonomial 0 (p 0)+wienerZeroPrepend (wienerTail p)=p := by
  apply lp.ext; funext m
  rw [lp.coeFn_add,Pi.add_apply]
  cases m with
  | zero => rw [wienerMonomial_apply,if_pos rfl,wienerZeroPrepend_zero,add_zero]
  | succ m => rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero m),wienerZeroPrepend_succ,
      wienerTail_apply,zero_add]

/-- A column bound for an arbitrary normed target, including
the scalar coordinate of the exact return derivative. -/
theorem norm_le_of_wiener_columns
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : WienerCoeffs →L[ℝ] E) {K : ℝ}
    (hCol : ∀ n, ‖L (wienerMonomial n 1)‖≤K) (v : WienerCoeffs) :
    ‖L v‖≤K*‖v‖ := by
  let f := fun n : ℕ => wienerMonomial n (v n)
  have hf : HasSum f v := lp.hasSum_single (by norm_num) v
  have h : L v = ∑' n, L (f n) := (congrArg L hf.tsum_eq.symm).trans (L.map_tsum hf.summable)
  have hB (n : ℕ) : ‖L (f n)‖≤K*|v n| := by
    have he : f n=v n • wienerMonomial n 1 := by
      rw [wienerMonomial_smul,mul_one]
    rw [he,map_smul,norm_smul,Real.norm_eq_abs,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hCol n) (abs_nonneg _)
  have hs := (wiener_abs_summable v).mul_left K
  have hNorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB hs
  rw [h,wiener_norm_eq v,←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hNorm).trans (hNorm.tsum_le_tsum hB hs)

/-- In the weighted chart, undo the head preconditioner
and preserve every tail coordinate of the Newton derivative. -/
def undoNewtonTangent (N : WienerCoeffs →L[ℝ] WienerCoeffs) : WienerCoeffs →L[ℝ] WienerCoeffs :=
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let head := wienerCoeffCLM 0
  N+J.comp (((4669:ℝ)/1000) • (head-head.comp N))

theorem undoNewtonTangent_apply_zero (N : WienerCoeffs →L[ℝ] WienerCoeffs) (v : WienerCoeffs) :
    undoNewtonTangent N v 0=((4669:ℝ)/1000)*v 0-((3669:ℝ)/1000)*N v 0 := by
  change (N v+wienerMonomial 0 (((4669:ℝ)/1000)*(v 0-N v 0))) 0=_
  rw [lp.coeFn_add,Pi.add_apply,wienerMonomial_apply,if_pos rfl]
  ring

theorem undoNewtonTangent_apply_succ (N : WienerCoeffs →L[ℝ] WienerCoeffs) (v : WienerCoeffs) (n : ℕ) :
    undoNewtonTangent N v (n+1)=N v (n+1) := by
  change (N v+wienerMonomial 0 (((4669:ℝ)/1000)*(v 0-N v 0))) (n+1)=_
  rw [lp.coeFn_add,Pi.add_apply,wienerMonomial_apply,if_neg (Nat.succ_ne_zero n),add_zero]

theorem undoNewtonTangent_eq_returnColumn {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) (v : WienerCoeffs) :
    undoNewtonTangent (fderiv ℝ lanfordWeightedNewton p) v=
      lanfordWeight (lanfordWienerReturnTangent (lanfordUnweight p) (lanfordUnweight v)) := by
  let eta := lanfordUnweight v
  let d := lanfordWienerReturnTangent (lanfordUnweight p) eta
  have h := lanfordWeightedNewton_tangent_eq_fderiv D v
  apply lp.ext; funext n
  cases n with
  | zero =>
    rw [undoNewtonTangent_apply_zero,←h,lanfordWeight_zero]
    change ((4669:ℝ)/1000)*v 0-((3669:ℝ)/1000)*
      lanfordWeight (eta-lanfordWienerPreconditioner (d-eta)) 0=10*d 0
    rw [lanfordWeight_zero]
    change ((4669:ℝ)/1000)*v 0-((3669:ℝ)/1000)*
      (10*(eta 0- (-(d 0-eta 0)+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-eta 0)) 0)))=10*d 0
    rw [wienerMonomial_apply,if_pos rfl,show eta 0=v 0/10 from lanfordUnweight_zero v]
    ring
  | succ n =>
    rw [undoNewtonTangent_apply_succ,←h,lanfordWeight_tail]
    change lanfordWeight (eta-lanfordWienerPreconditioner (d-eta)) (n+1)=d (n+1)
    rw [lanfordWeight_tail]
    change eta (n+1)- (-(d (n+1)-eta (n+1))+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-eta 0)) (n+1))=d (n+1)
    rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero n)]
    ring

def lanfordReturnDerivative (p : WienerCoeffs) : WienerCoeffs →L[ℝ] WienerCoeffs :=
  undoNewtonTangent (fderiv ℝ lanfordWeightedNewton p)

theorem lanfordWeightedReturn_eq_newton_adjustment (p : WienerCoeffs) :
    lanfordWeightedReturn p = lanfordWeightedNewton p+
      wienerMonomial 0 (((4669:ℝ)/1000)*(p 0-lanfordWeightedNewton p 0)) := by
  let H := lanfordUnweight p
  let d := lanfordWienerReturn H
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change lanfordWeight d 0=(lanfordWeight
        (H-lanfordWienerPreconditioner (d-H))+
      wienerMonomial 0 (((4669:ℝ)/1000)*(p 0-lanfordWeight
        (H-lanfordWienerPreconditioner (d-H)) 0))) 0
    rw [lp.coeFn_add,Pi.add_apply,wienerMonomial_apply,if_pos rfl]
    simp only [lanfordWeight_zero]
    change 10*d 0=10*(H 0- (-(d 0-H 0)+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-H 0)) 0))+
      ((4669:ℝ)/1000)*(p 0-10*(H 0- (-(d 0-H 0)+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-H 0)) 0)))
    rw [wienerMonomial_apply,if_pos rfl,show H 0=p 0/10 from lanfordUnweight_zero p]
    ring
  | succ n =>
    change lanfordWeight d (n+1)=(lanfordWeight
        (H-lanfordWienerPreconditioner (d-H))+
      wienerMonomial 0 (((4669:ℝ)/1000)*(p 0-lanfordWeight
        (H-lanfordWienerPreconditioner (d-H)) 0))) (n+1)
    rw [lp.coeFn_add,Pi.add_apply,wienerMonomial_apply,if_neg (Nat.succ_ne_zero n),add_zero]
    simp only [lanfordWeight_tail]
    change d (n+1)=H (n+1)- (-(d (n+1)-H (n+1))+
      wienerMonomial 0 ((1+(1000:ℝ)/3669)*(d 0-H 0)) (n+1))
    rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero n)]
    ring

theorem lanfordWeightedReturn_hasFDerivAt {p : WienerCoeffs}
    (D : LanfordWienerDomain (lanfordUnweight p)) :
    HasFDerivAt lanfordWeightedReturn (lanfordReturnDerivative p) p := by
  let J := lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0
  let head := wienerCoeffCLM 0
  let N := fderiv ℝ lanfordWeightedNewton p
  have hN : HasFDerivAt lanfordWeightedNewton N p :=
    (lanfordWeightedNewton_differentiableAt D).hasFDerivAt
  have hH := head.hasFDerivAt.comp p ((hasFDerivAt_id p).sub hN)
  have hJ := J.hasFDerivAt.comp p (hH.const_smul ((4669:ℝ)/1000))
  have h := hN.add hJ
  convert h using 1
  · funext x
    exact lanfordWeightedReturn_eq_newton_adjustment x

#print axioms lanfordWeightedReturn_hasFDerivAt

#print axioms norm_le_of_wiener_columns
#print axioms undoNewtonTangent_eq_returnColumn

end
end FeigenbaumTangency
