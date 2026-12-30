import NT.DynamicalSystems.BasinCrisis.ReferencePlaqueAccessibility

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology NNReal BasinCrisis

noncomputable section

set_option maxHeartbeats 1200000 in
/-- A nondegenerate solution of the lifted displacement equation
persists under a uniform C¹ perturbation on a small closed ball.
The displacement is kept fixed, so a deck displacement continues
to give a fixed point downstairs. -/
theorem fixed_displacement_persists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {R : E→E} (hR : ContDiff ℝ 1 R) {p b : E} (hFix : R p=p+b)
    (J : E ≃L[ℝ] E) (hJ : (J : E→L[ℝ] E)=fderiv ℝ R p-ContinuousLinearMap.id ℝ E)
    {a : ℝ} (ha : 0<a) :
    ∃ s r : ℝ, 0<s ∧ s<a ∧ 0<r ∧
      ∀ L : E→E, Differentiable ℝ L →
        (∀ x∈Metric.closedBall p s, ‖L x-R x‖ ≤ r) →
        (∀ x∈Metric.closedBall p s, ‖fderiv ℝ L x-fderiv ℝ R x‖ ≤ r) →
        ∃ q∈Metric.closedBall p s, L q=q+b ∧
          ∀ y∈Metric.closedBall p s, L y=y+b → y=q := by
  let Q : E→L[ℝ] E := J.symm
  let M := max 1 ‖Q‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0<M := zero_lt_one.trans_le hM
  let e := 1/(4*M)
  have he : 0<e := div_pos one_pos (by positivity)
  have hMe : M*e=1/4 := by dsimp only [e]; field_simp [hM₀.ne']
  obtain ⟨d,hd,hCl⟩ := Metric.continuousAt_iff.1 (hR.continuous_fderiv (by norm_num)).continuousAt e he
  let s := min (a/2) (d/2)
  have hs : 0<s := lt_min (half_pos ha) (half_pos hd)
  have hs' : s<a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hsD : s<d := (min_le_right _ _).trans_lt (half_lt_self hd)
  let r := min e (s*e)
  have hr : 0<r := lt_min he (mul_pos hs he)
  refine ⟨s,r,hs,hs',hr,fun L hL hNear hNearD => ?_⟩
  let S := Metric.closedBall p s
  let T (x : E) := x-Q (L x-x-b)
  have hp : p∈S := Metric.mem_closedBall_self hs.le
  have hTD (x : E) : HasFDerivAt T (Q.comp (fderiv ℝ R p-fderiv ℝ L x)) x := by
    have ht := (hasFDerivAt_id x).sub (Q.hasFDerivAt.comp x
      (((hL x).hasFDerivAt.sub (hasFDerivAt_id x)).sub_const b))
    convert ht using 1
    apply ContinuousLinearMap.ext
    intro v
    have hv : Q (fderiv ℝ R p v-v)=v := by
      have hh := congrArg (fun P : E→L[ℝ] E => P v) hJ
      change J v=fderiv ℝ R p v-v at hh
      rw [←hh]
      exact J.symm_apply_apply v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    simp only [map_sub] at hv ⊢
    have hh := congrArg (fun x => x+Q v) hv
    change Q (fderiv ℝ R p v)-Q v+Q v=v+Q v at hh
    rw [sub_add_cancel] at hh
    rw [hh]
    abel
  have hDt (x : E) (hx : x∈S) : ‖Q.comp (fderiv ℝ R p-fderiv ℝ L x)‖ ≤ 1/2 := by
    have hxp : dist x p<d := (Metric.mem_closedBall.mp hx).trans_lt hsD
    have hh := hCl hxp
    have hNorm : ‖fderiv ℝ R p-fderiv ℝ R x‖ ≤ e := by
      simpa only [dist_eq_norm,norm_sub_rev] using hh.le
    have hNear' : ‖fderiv ℝ R x-fderiv ℝ L x‖ ≤ e := by
      rw [norm_sub_rev]
      exact (hNearD x hx).trans (min_le_left _ _)
    have hDiff : ‖fderiv ℝ R p-fderiv ℝ L x‖ ≤ 2*e := by
      rw [show fderiv ℝ R p-fderiv ℝ L x=
        (fderiv ℝ R p-fderiv ℝ R x)+(fderiv ℝ R x-fderiv ℝ L x) by abel]
      exact (norm_add_le _ _).trans (by linarith only [hNorm,hNear'])
    calc
      _ ≤ ‖Q‖*‖fderiv ℝ R p-fderiv ℝ L x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M*(2*e) := mul_le_mul (le_max_right _ _) hDiff (norm_nonneg _) hM₀.le
      _ = _ := by rw [mul_left_comm,hMe]; norm_num
  have hLip (x y : E) (hx : x∈S) (hy : y∈S) : ‖T x-T y‖ ≤ (1/2)*‖x-y‖ :=
    (convex_closedBall p s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hTD x).hasFDerivWithinAt) hDt hy hx
  have hTp : ‖T p-p‖ ≤ s/4 := by
    have hEq : T p-p= -Q (L p-R p) := by
      dsimp [T]
      have hh : L p-p-b=L p-R p := by rw [hFix]; abel
      rw [hh]
      abel
    rw [hEq,norm_neg]
    calc
      _ ≤ ‖Q‖*‖L p-R p‖ := Q.le_opNorm _
      _ ≤ M*(s*e) := mul_le_mul (le_max_right _ _) ((hNear p hp).trans (min_le_right _ _))
        (norm_nonneg _) hM₀.le
      _ = _ := by rw [mul_left_comm,hMe]; ring
  have hIn : MapsTo T S S := by
    intro x hx
    have hh : ‖T x-p‖ ≤ ‖T x-T p‖+‖T p-p‖ := by
      rw [show T x-p=(T x-T p)+(T p-p) by abel]
      exact norm_add_le _ _
    have hx' : ‖x-p‖ ≤ s := by
      simpa only [S,Metric.mem_closedBall,dist_eq_norm] using hx
    change T x∈Metric.closedBall p s
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith only [hh,hLip x p hx hp,hTp,hx',hs]
  have hCon : ContractingWith (1/2:ℝ≥0) (hIn.restrict T S S) :=
    ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun x y => by
      change dist (T x.val) (T y.val) ≤ ((1/2:ℝ≥0):ℝ)*dist x.val y.val
      simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hLip x.val y.val x.2 y.2)⟩
  obtain ⟨q,hq,hFixed,_,_⟩ := hCon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hIn hp
    (edist_ne_top _ _)
  have hEq (x : E) : IsFixedPt T x ↔ L x=x+b := by
    change x-Q (L x-x-b)=x ↔ L x=x+b
    constructor <;> intro h
    · have hz : Q (L x-x-b)=0 := by
        have hh := congrArg (fun y => x-y) h
        simpa only [sub_sub_cancel,sub_self] using hh
      have hzero : L x-x-b=0 := J.symm.injective (by
        change Q (L x-x-b)=Q 0
        rwa [map_zero])
      rw [sub_eq_zero] at hzero
      exact sub_eq_iff_eq_add'.mp hzero
    · rw [h,add_sub_cancel_left,sub_self,map_zero,sub_zero]
  refine ⟨q,hq,(hEq q).mp hFixed,fun y hy hy' => ?_⟩
  have hd := hLip y q hy hq
  rw [(hEq y).mpr hy',hFixed] at hd
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hd,norm_nonneg (y-q)]))

#print axioms fixed_displacement_persists

end
end BasinCrisis
