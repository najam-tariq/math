import NT.DynamicalSystems.BasinCrisis.PairedConeDistortion

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

def forwardConeDirection (L : LiftState→LiftState) (p : LiftState)
    (v : CenterVector) : ℕ→CenterVector
  | 0 => v
  | j+1 => coneSlope (fderiv ℝ L ((L^[j]) p)) (forwardConeDirection L p v j)

def horizontalLiftJacobian (L : LiftState→LiftState) (p : LiftState)
    (v : CenterVector) (n : ℕ) : ℝ :=
  (fderiv ℝ (L^[n]) p (1,v)).1

private theorem forwardConeDirection_norm {L : LiftState→LiftState}
    {S : Set LiftState} {Λ A B H : ℝ} (hJet : HorizontalConeJetBounds L S Λ A B H)
    (p : LiftState) (hp : ∀ j : ℕ, ((L^[j]) p)∈S) (v : CenterVector) (hv : ‖v‖≤1) :
    ∀ j, ‖forwardConeDirection L p v j‖≤1 := by
  intro j
  induction j with
  | zero => exact hv
  | succ j ih =>
    let w := fderiv ℝ L ((L^[j]) p) (1,forwardConeDirection L p v j)
    have hPos : 0<w.1 := (zero_lt_one.trans hJet.expander).trans_le (hJet.expansion _ (hp j) _ ih)
    change ‖w.1⁻¹ • w.2‖≤1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hPos.le),←div_eq_inv_mul]
    exact (div_le_iff₀ hPos).mpr (by simpa only [one_mul] using hJet.cone _ (hp j) _ ih)

theorem horizontalLiftJacobian_product {L : LiftState→LiftState} (hL : Differentiable ℝ L)
    {S : Set LiftState} {Λ A B H : ℝ} (hJet : HorizontalConeJetBounds L S Λ A B H)
    (p : LiftState) (hp : ∀ j : ℕ, ((L^[j]) p)∈S) (v : CenterVector) (hv : ‖v‖≤1)
    (n : ℕ) :
    horizontalLiftJacobian L p v n =
      ∏ j ∈ range n, (fderiv ℝ L ((L^[j]) p) (1,forwardConeDirection L p v j)).1 := by
  let u := forwardConeDirection L p v
  let w j := fderiv ℝ L ((L^[j]) p) (1,u j)
  let P n := ∏ j ∈ range n, (w j).1
  have hPos (j : ℕ) : 0<(w j).1 :=
    (zero_lt_one.trans hJet.expander).trans_le
      (hJet.expansion _ (hp j) _ (forwardConeDirection_norm hJet p hp v hv j))
  have hStep (j : ℕ) : w j=(w j).1 • ((1:ℝ),u (j+1)) := by
    apply Prod.ext
    · change (w j).1=(w j).1*1
      rw [mul_one]
    · change (w j).2=(w j).1 • ((w j).1⁻¹ • (w j).2)
      rw [smul_smul,mul_inv_cancel₀ (hPos j).ne',one_smul]
  have hDer (n : ℕ) : fderiv ℝ (L^[n]) p (1,v)=P n • ((1:ℝ),u n) := by
    induction n with
    | zero => simp [P,u,forwardConeDirection]
    | succ n ih =>
      rw [iterate_succ',fderiv_comp p (hL _) ((hL.iterate n) _),ContinuousLinearMap.comp_apply,
        ih,ContinuousLinearMap.map_smul]
      change P n • w n=P (n+1) • ((1:ℝ),u (n+1))
      conv_lhs => rw [hStep n,smul_smul]
      simp only [P,Finset.prod_range_succ]
  unfold horizontalLiftJacobian
  rw [hDer]
  change P n*1=_
  rw [mul_one]

set_option maxHeartbeats 1200000 in
/-- Two exponentially tracking lifted orbits have uniformly
comparable horizontal Jacobians on propagated expanding cone
directions, provided both orbits remain in the indicated cone band. -/
theorem lifted_tracking_jacobian_comparison {L : LiftState→LiftState} (hL : ContDiff ℝ 2 L)
    {lo hi Λ A B H : ℝ}
    (hJet : HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) Λ A B H)
    (hRoom : 2*(A+B)≤Λ) (p q : LiftState)
    (hp : ∀ j : ℕ, ((L^[j]) p).2.2∈Icc lo hi) (hq : ∀ j : ℕ, ((L^[j]) q).2.2∈Icc lo hi)
    (v w : CenterVector) (hv : ‖v‖≤1) (hw : ‖w‖≤1)
    {C theta : ℝ} (hC : 0≤C) (ht : 0<theta) (ht' : theta<1)
    (hTrack : ∀ j : ℕ, ‖(L^[j]) p-(L^[j]) q‖≤C*theta^j) :
    let M := H*C/(1-theta)
    ∀ n : ℕ,
      |log (horizontalLiftJacobian L p v n)-log (horizontalLiftJacobian L q w n)|
        ≤(A*(4+(4/Λ)*M)+M)/Λ := by
  let D j := fderiv ℝ L ((L^[j]) p)
  let E j := fderiv ℝ L ((L^[j]) q)
  let V := forwardConeDirection L p v
  let W := forwardConeDirection L q w
  let S := liftProjection ⁻¹' physicalWindow lo hi
  have hS : Convex ℝ S := by
    rw [show S=(univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc lo hi) by
      ext z; simp [S,physicalWindow,liftProjection]]
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_univ.prod (convex_Icc _ _))
  have hD' : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
  have hDiff (j : ℕ) : ‖D j-E j‖≤(H*C)*theta^j := by
    have hh := hS.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hD' y)
      (fun y hy => hJet.hessian y hy) (hq j) (hp j)
    have h := mul_le_mul_of_nonneg_left (hTrack j) hJet.hessian_nonneg
    change ‖D j-E j‖≤_
    exact hh.trans (by simpa only [mul_assoc] using h)
  have hSum (n : ℕ) : (∑ j ∈ range n, ‖D j-E j‖)≤H*C/(1-theta) := by
    calc
      _ ≤ ∑ j ∈ range n, (H*C)*theta^j := sum_le_sum (fun j _ => hDiff j)
      _ = (H*C)*(∑ j ∈ range n, theta^j) := by rw [Finset.mul_sum]
      _ ≤ (H*C)*(1-theta)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hJet.hessian_nonneg hC)
        rw [geom_sum_eq ht'.ne,←one_div]
        have hEq : (theta^n-1)/(theta-1)=(1-theta^n)/(1-theta) := by
          field_simp [sub_ne_zero.mpr ht'.ne,sub_ne_zero.mpr ht'.ne']
          <;> ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg ht.le _)) (sub_nonneg.mpr ht'.le)
      _ = _ := by rw [div_eq_mul_inv]
  have hV := forwardConeDirection_norm hJet p hp v hv
  have hW := forwardConeDirection_norm hJet q hq w hw
  have hComparison := paired_horizontal_log_product D E V W (zero_lt_one.trans hJet.expander)
    hJet.horizontalCross_nonneg hRoom
    hV hW (fun j => hJet.expansion _ (hp j) _ (hV j))
    (fun j => hJet.expansion _ (hq j) _ (hW j)) (fun j => hJet.cone _ (hq j) _ (hW j))
    (fun j z => by simpa only [Real.norm_eq_abs] using hJet.horizontalCross _ (hp j) z)
    (fun j z => hJet.centerBlock _ (hp j) z) (fun _ => rfl) (fun _ => rfl) hSum
  intro M n
  have hL' := hL.differentiable (by norm_num)
  rw [horizontalLiftJacobian_product hL' hJet p hp v hv,
    horizontalLiftJacobian_product hL' hJet q hq w hw]
  exact hComparison n

#print axioms horizontalLiftJacobian_product
#print axioms lifted_tracking_jacobian_comparison

end
end BasinCrisis
