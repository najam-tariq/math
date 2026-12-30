import Witness.LanfordWeightedReturnBlocks

namespace FeigenbaumTangency
open Set Function
noncomputable section

def wienerOriginUnit : WienerCoeffs := wienerMonomial 0 1

@[simp] theorem wienerTail_originUnit : wienerTail wienerOriginUnit=0 := by
  apply lp.ext
  funext n
  change wienerMonomial 0 1 (n+1)=0
  rw [wienerMonomial_apply,if_neg (Nat.succ_ne_zero n)]

def wienerStableInsertion (ell : WienerCoeffs →L[ℝ] ℝ) : WienerCoeffs →L[ℝ] WienerCoeffs :=
  wienerZeroPrependCLM-
    (ContinuousLinearMap.toSpanSingleton ℝ wienerOriginUnit).comp (ell.comp wienerZeroPrependCLM)

theorem wienerStableInsertion_apply (ell : WienerCoeffs →L[ℝ] ℝ) (y : WienerCoeffs) :
    wienerStableInsertion ell y=wienerZeroPrepend y-(ell (wienerZeroPrepend y)) • wienerOriginUnit := rfl

theorem wienerStableInsertion_kernel {ell : WienerCoeffs →L[ℝ] ℝ}
    (h0 : ell wienerOriginUnit=1) (y : WienerCoeffs) :
    ell (wienerStableInsertion ell y)=0 := by
  rw [wienerStableInsertion_apply,map_sub,map_smul,smul_eq_mul,h0,mul_one,sub_self]

@[simp] theorem wienerStableInsertion_tail (ell : WienerCoeffs →L[ℝ] ℝ) (y : WienerCoeffs) :
    wienerTail (wienerStableInsertion ell y)=y := by
  rw [wienerStableInsertion_apply,←wienerTailCLM_apply,map_sub,map_smul,
    wienerTailCLM_apply,wienerTailCLM_apply,wienerTail_zeroPrepend,wienerTail_originUnit,smul_zero,sub_zero]

theorem wienerStableInsertion_of_kernel {ell : WienerCoeffs →L[ℝ] ℝ}
    (h0 : ell wienerOriginUnit=1) {v : WienerCoeffs} (hv : ell v=0) :
    wienerStableInsertion ell (wienerTail v)=v := by
  have hh : v 0 • wienerOriginUnit+wienerZeroPrepend (wienerTail v)=v := by
    rw [wienerOriginUnit,wienerMonomial_smul,mul_one,wiener_head_add_tail]
  have ht := congrArg ell hh
  rw [map_add,map_smul,smul_eq_mul,h0,mul_one,hv] at ht
  rw [wienerStableInsertion_apply,sub_eq_add_neg,←neg_smul,←eq_neg_of_add_eq_zero_left ht,add_comm,hh]

def wienerStableChartMap (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs) :
    WienerCoeffs →L[ℝ] ℝ × WienerCoeffs :=
  ell.prod (wienerTailCLM.comp (ContinuousLinearMap.id ℝ WienerCoeffs-
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp ell))

def wienerStableChartInv (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs) :
    (ℝ × WienerCoeffs) →L[ℝ] WienerCoeffs :=
  (ContinuousLinearMap.toSpanSingleton ℝ e).comp (ContinuousLinearMap.fst ℝ ℝ WienerCoeffs)+
    (wienerStableInsertion ell).comp (ContinuousLinearMap.snd ℝ ℝ WienerCoeffs)

theorem wienerStableChartMap_apply (ell : WienerCoeffs →L[ℝ] ℝ) (e v : WienerCoeffs) :
    wienerStableChartMap ell e v=(ell v,wienerTail (v-ell v • e)) := rfl

theorem wienerStableChartInv_apply (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs)
    (z : ℝ × WienerCoeffs) :
    wienerStableChartInv ell e z=z.1 • e+wienerStableInsertion ell z.2 := rfl

def wienerStableChart (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs)
    (h0 : ell wienerOriginUnit=1) (he : ell e=1) : WienerCoeffs ≃L[ℝ] ℝ × WienerCoeffs :=
  ContinuousLinearEquiv.equivOfInverse (wienerStableChartMap ell e) (wienerStableChartInv ell e) (by
    intro v
    rw [wienerStableChartMap_apply,wienerStableChartInv_apply]
    have h : ell (v-ell v • e)=0 := by rw [map_sub,map_smul,smul_eq_mul,he,mul_one,sub_self]
    rw [wienerStableInsertion_of_kernel h0 h]
    abel) (by
    intro z
    rw [wienerStableChartInv_apply,wienerStableChartMap_apply]
    have h : ell (z.1 • e+wienerStableInsertion ell z.2)=z.1 := by
      rw [map_add,map_smul,smul_eq_mul,he,mul_one,wienerStableInsertion_kernel h0,add_zero]
    rw [h,add_sub_cancel_left,wienerStableInsertion_tail])

theorem wienerStableChart_apply (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs)
    (h0 : ell wienerOriginUnit=1) (he : ell e=1) (v : WienerCoeffs) :
    wienerStableChart ell e h0 he v=(ell v,wienerTail (v-ell v • e)) := rfl

theorem wienerStableChart_symm_apply (ell : WienerCoeffs →L[ℝ] ℝ) (e : WienerCoeffs)
    (h0 : ell wienerOriginUnit=1) (he : ell e=1) (z : ℝ×WienerCoeffs) :
    (wienerStableChart ell e h0 he).symm z=z.1 • e+wienerStableInsertion ell z.2 := rfl

/-- In these coordinates the actual expanding line and
invariant hyperplane put the derivative in diagonal form. -/
theorem wienerStableChart_conjugates_derivative
    {A : WienerCoeffs →L[ℝ] WienerCoeffs} {ell : WienerCoeffs →L[ℝ] ℝ}
    {e : WienerCoeffs} {lam : ℝ} (h0 : ell wienerOriginUnit=1) (he : ell e=1)
    (hAe : A e=lam • e) (hEll : ∀ v, ell (A v)=lam*ell v)
    (hS : ∀ v, ell v=0 → ‖wienerTail (A v)‖≤((49:ℝ)/50)*‖wienerTail v‖) :
    ∃ B : WienerCoeffs →L[ℝ] WienerCoeffs, ‖B‖≤(49:ℝ)/50 ∧
      ∀ z : ℝ×WienerCoeffs, let C := wienerStableChart ell e h0 he
        C (A (C.symm z))=(lam*z.1,B z.2) := by
  let B := wienerTailCLM.comp (A.comp (wienerStableInsertion ell))
  have hB : ‖B‖≤(49:ℝ)/50 := B.opNorm_le_bound (by norm_num) (fun y => by
    change ‖wienerTail (A (wienerStableInsertion ell y))‖≤((49:ℝ)/50)*‖y‖
    have hh := hS (wienerStableInsertion ell y) (wienerStableInsertion_kernel h0 y)
    rwa [wienerStableInsertion_tail] at hh)
  refine ⟨B,hB,?_⟩
  intro z
  dsimp only
  rw [wienerStableChart_symm_apply,wienerStableChart_apply,map_add,map_smul,hAe,smul_smul]
  have hz : ell ((z.1*lam) • e+A (wienerStableInsertion ell z.2))=lam*z.1 := by
    rw [map_add,map_smul,smul_eq_mul,he,mul_one,hEll,wienerStableInsertion_kernel h0,mul_zero,add_zero,mul_comm]
  rw [hz,mul_comm lam z.1,add_sub_cancel_left]
  rfl

#print axioms wienerStableChart_conjugates_derivative

end
end FeigenbaumTangency
