import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem lift_weight {a K E : ℝ} {i j : ℕ} (hK : 2 ≤ K) (hE : 0 ≤ E)
    (ha : a ≤ K^i*E) (hij : i ≤ j) : a ≤ K^j*E :=
  ha.trans (budget_weight_mono hK hE hij)

private theorem lift_power {a K : ℝ} {i j : ℕ} (hK : 2 ≤ K)
    (ha : a ≤ K^i) (hij : i ≤ j) : a ≤ K^j :=
  ha.trans (budget_pow_mono hK hij)

private theorem budget_merge {a b K E : ℝ} {i j : ℕ} (n : ℕ)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (ha : a ≤ K^i*E) (hb : b ≤ K^j*E)
    (hi : i ≤ n) (hj : j ≤ n) : a+b ≤ K^(n+1)*E :=
  (add_le_add (lift_weight hK hE ha hi) (lift_weight hK hE hb hj)).trans (budget_double hK hE n)

private theorem budget_merge_pow {a b K : ℝ} {i j : ℕ} (n : ℕ) (hK : 2 ≤ K)
    (ha : a ≤ K^i) (hb : b ≤ K^j) (hi : i ≤ n) (hj : j ≤ n) : a+b ≤ K^(n+1) := by
  simpa only [mul_one] using budget_merge n hK (zero_le_one : (0:ℝ) ≤ 1)
    (by simpa only [mul_one] using ha) (by simpa only [mul_one] using hb) hi hj

private theorem budget_quad {a b c d K E : ℝ} (n : ℕ) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (ha : a ≤ K^n*E) (hb : b ≤ K^n*E) (hc : c ≤ K^n*E) (hd : d ≤ K^n*E) :
    a+b+c+d ≤ K^(n+2)*E := by
  rw [add_assoc (a+b) c d]
  exact budget_merge (n+1) hK hE
    (budget_merge n hK hE ha hb le_rfl le_rfl)
    (budget_merge n hK hE hc hd le_rfl le_rfl) le_rfl le_rfl

private theorem mul_pow_bound {s : ℝ} {a b : NewtonAnalytic s} {K : ℝ} {i j : ℕ}
    (hK : 2 ≤ K) (ha : ‖a.val‖ ≤ K^i) (hb : ‖b.val‖ ≤ K^j) :
    ‖(a*b).val‖ ≤ K^(i+j) := by
  simpa only [mul_one] using newtonBudget_mul hK (E:=1) ha (by simpa only [mul_one] using hb)

private theorem smul_pow_bound {s : ℝ} {a : ℂ} {b : NewtonAnalytic s} {K : ℝ} {i j : ℕ}
    (hK : 2 ≤ K) (ha : ‖a‖ ≤ K^i) (hb : ‖b.val‖ ≤ K^j) :
    ‖(a • b).val‖ ≤ K^(i+j) := by
  simpa only [mul_one] using newtonBudget_smul hK (E:=1) ha (by simpa only [mul_one] using hb)

structure NewtonSlowBudget {s : ℝ} (S : NewtonSlowReduction (NewtonAnalytic s)) (K E : ℝ) : Prop where
  m0 : ‖S.m0‖ ≤ K^3*E
  mv : ‖S.mv‖ ≤ K^4
  fast0 : ‖S.fast0.val‖ ≤ K^5*E
  fastv : ‖S.fastv.val‖ ≤ K^6
  slow0 : ‖S.slow0.val‖ ≤ K^7*E
  slowv : ‖S.slowv.val‖ ≤ K^8

theorem newtonSlowBudget_map {R s K E : ℝ} {S : NewtonSlowReduction (NewtonAnalytic R)}
    (hS : NewtonSlowBudget S K E) (h : s ≤ R) :
    NewtonSlowBudget (mapSlow (newtonRestrict h) S) K E :=
  ⟨hS.m0, hS.mv, (newtonRestrict_val_norm_le h _).trans hS.fast0,
    (newtonRestrict_val_norm_le h _).trans hS.fastv, (newtonRestrict_val_norm_le h _).trans hS.slow0,
    (newtonRestrict_val_norm_le h _).trans hS.slowv⟩

/-- Bounds for the two slow data and both eliminated fast responses
using the actual slow mean pivot. -/
theorem reduceSlow_budget {s K E : ℝ} (hs : 0 < s) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (B : CoupledNewtonData (NewtonAnalytic s)) (hB : NewtonColumnsBound B K)
    (hr : NewtonResidualsBound B E) (x0 xm xv : NewtonAnalytic s)
    (hx0 : ‖x0.val‖ ≤ E) (hxm : ‖xm.val‖ ≤ K) (hxv : ‖xv.val‖ ≤ K)
    (hp : K⁻¹ ≤ ‖newtonMean hs (B.slowColumnM xm)‖) :
    NewtonSlowBudget (B.reduceSlow (newtonMean hs) x0 xm xv) K E := by
  let S := B.reduceSlow (newtonMean hs) x0 xm xv
  let a := B.slowColumnM xm
  let b := B.slowColumnV xv
  let f := B.slowData x0
  have hD : ‖B.D.val‖ ≤ K^1 := by simpa only [pow_one] using hB.D
  have hM : ‖xm.val‖ ≤ K^1 := by simpa only [pow_one] using hxm
  have hV : ‖xv.val‖ ≤ K^1 := by simpa only [pow_one] using hxv
  have hX : ‖x0.val‖ ≤ K^0*E := by simpa only [pow_zero, one_mul] using hx0
  have ha : ‖a.val‖ ≤ K^3 := by
    apply (norm_add_le B.sm.val (B.D*xm).val).trans
    exact budget_merge_pow 2 (i := 1) hK (by simpa only [pow_one] using hB.sm)
      (mul_pow_bound hK hD hM) (by decide) le_rfl
  have hb : ‖b.val‖ ≤ K^3 := by
    apply (norm_add_le B.sv.val (B.D*xv).val).trans
    exact budget_merge_pow 2 (i := 1) hK (by simpa only [pow_one] using hB.sv)
      (mul_pow_bound hK hD hV) (by decide) le_rfl
  have hf : ‖f.val‖ ≤ K^2*E := by
    apply (norm_sub_le B.slowRhs.val (B.D*x0).val).trans
    exact budget_merge 1 (i := 0) hK hE (by simpa only [pow_zero, one_mul] using hr.slow)
      (newtonBudget_mul hK hD hX) (by decide) le_rfl
  have hm0 : ‖S.m0‖ ≤ K^3*E := by
    have hh := newtonMean_div_bound hs (by linarith) f a hp
    exact hh.trans (budget_product hK (norm_nonneg _) (by linarith)
      (show K ≤ K^1 by rw [pow_one]) hf)
  have hmv : ‖S.mv‖ ≤ K^4 := by
    change ‖-newtonMean hs b / newtonMean hs a‖ ≤ _
    rw [neg_div, norm_neg]
    have hh := newtonMean_div_bound hs (by linarith) b a hp
    apply hh.trans
    simpa only [mul_one] using budget_product hK (norm_nonneg b.val) (by linarith)
      (show K ≤ K^1 by rw [pow_one]) (show ‖b.val‖ ≤ K^3*1 by simpa only [mul_one] using hb)
  refine ⟨hm0, hmv, ?_, ?_, ?_, ?_⟩
  · change ‖(x0+S.m0 • xm).val‖ ≤ _
    exact (norm_add_le _ _).trans (budget_merge 4 hK hE hX
      (newtonBudget_smul_left_weight hK hm0 hM) (by decide) (by decide))
  · change ‖(xv+S.mv • xm).val‖ ≤ _
    exact (norm_add_le _ _).trans (budget_merge_pow 5 hK hV
      (smul_pow_bound hK hmv hM) (by decide) (by decide))
  · change ‖(f-S.m0 • a).val‖ ≤ _
    exact (norm_sub_le _ _).trans (budget_merge 6 hK hE hf
      (newtonBudget_smul_left_weight hK hm0 ha) (by decide) (by decide))
  · change ‖-(b+S.mv • a).val‖ ≤ _
    rw [norm_neg]
    exact (norm_add_le _ _).trans (budget_merge_pow 7 hK hb
      (smul_pow_bound hK hmv ha) (by decide) (by decide))

structure NewtonTangentBudget {s : ℝ} (W : NewtonTangentReduction (NewtonAnalytic s)) (K E : ℝ) : Prop where
  v0 : ‖W.v0‖ ≤ K^12*E
  vq : ‖W.vq‖ ≤ K^2
  tangent0 : ‖W.tangent0.val‖ ≤ K^25*E
  tangentq : ‖W.tangentq.val‖ ≤ K^15

theorem newtonTangentBudget_map {R s K E : ℝ} {W : NewtonTangentReduction (NewtonAnalytic R)}
    (hW : NewtonTangentBudget W K E) (h : s ≤ R) :
    NewtonTangentBudget (mapTangent (newtonRestrict h) W) K E :=
  ⟨hW.v0,hW.vq,(newtonRestrict_val_norm_le h _).trans hW.tangent0,
    (newtonRestrict_val_norm_le h _).trans hW.tangentq⟩

/-- The mean-free tangent equations retain the actual height shear,
including its coefficient in the free slow direction. -/
theorem reduceTangent_budget {s K E : ℝ} (hs : 0 < s) (hK : 2 ≤ K) (hE : 0 ≤ E)
    (B : CoupledNewtonData (NewtonAnalytic s)) (hB : NewtonColumnsBound B K)
    (hr : NewtonResidualsBound B E) (S : NewtonSlowReduction (NewtonAnalytic s))
    (hS : NewtonSlowBudget S K E) (y0 yv : NewtonAnalytic s)
    (hy0 : ‖y0.val‖ ≤ K^8*E) (hyv : ‖yv.val‖ ≤ K^9)
    (hp : K⁻¹ ≤ ‖newtonMean hs (B.tangentColumn S yv)‖) :
    NewtonTangentBudget (B.reduceTangent (newtonMean hs) S y0 yv) K E := by
  let W := B.reduceTangent (newtonMean hs) S y0 yv
  let a := B.tangentColumn S yv
  let f := B.tangentData S y0
  have hU : ‖B.U.val‖ ≤ K^1 := by simpa only [pow_one] using hB.U
  have hT : ‖B.T.val‖ ≤ K^1 := by simpa only [pow_one] using hB.T
  have htm : ‖B.tm.val‖ ≤ K^1 := by simpa only [pow_one] using hB.tm
  have ha : ‖a.val‖ ≤ K^12 := by
    have hu := lift_power hK (mul_pow_bound hK hU hS.fastv) (show 1+6≤10 by decide)
    have ht := mul_pow_bound hK hT hyv
    have hm := lift_power hK (smul_pow_bound hK hS.mv htm) (show 4+1≤10 by decide)
    have hv := lift_power hK (show ‖B.tv.val‖ ≤ K^1 by simpa only [pow_one] using hB.tv)
      (show 1≤10 by decide)
    have hh := (norm_add_le ((B.U*S.fastv+B.T*yv+S.mv • B.tm).val) B.tv.val).trans
      (add_le_add ((norm_add_le ((B.U*S.fastv+B.T*yv).val) (S.mv • B.tm).val).trans
        (add_le_add (norm_add_le (B.U*S.fastv).val (B.T*yv).val) le_rfl)) le_rfl)
    exact hh.trans (by
      simpa only [mul_one] using budget_quad 10 hK (zero_le_one : (0:ℝ) ≤ 1)
        (by simpa only [mul_one] using hu) (by simpa only [mul_one] using ht)
        (by simpa only [mul_one] using hm) (by simpa only [mul_one] using hv))
  have hf : ‖f.val‖ ≤ K^11*E := by
    have hr' := lift_weight hK hE (show ‖B.tangentRhs.val‖ ≤ K^0*E by simpa only [pow_zero,one_mul] using hr.tangent)
      (show 0≤9 by decide)
    have hu := lift_weight hK hE (newtonBudget_mul hK hU hS.fast0) (show 1+5≤9 by decide)
    have ht := newtonBudget_mul hK hT hy0
    have hm := lift_weight hK hE (newtonBudget_smul_left_weight hK hS.m0 htm) (show 3+1≤9 by decide)
    have hh := (norm_sub_le ((B.tangentRhs-B.U*S.fast0-B.T*y0).val) (S.m0 • B.tm).val).trans
      (add_le_add ((norm_sub_le ((B.tangentRhs-B.U*S.fast0).val) (B.T*y0).val).trans
        (add_le_add (norm_sub_le B.tangentRhs.val (B.U*S.fast0).val) le_rfl)) le_rfl)
    exact hh.trans (budget_quad 9 hK hE hr' hu ht hm)
  have hv0 : ‖W.v0‖ ≤ K^12*E := by
    have hh := newtonMean_div_bound hs (by linarith) f a hp
    exact hh.trans (budget_product hK (norm_nonneg _) (by linarith)
      (show K ≤ K^1 by rw [pow_one]) hf)
  have hvq : ‖W.vq‖ ≤ K^2 := by
    change ‖-newtonMean hs B.T / newtonMean hs a‖ ≤ _
    rw [neg_div, norm_neg]
    have hh := newtonMean_div_bound hs (by linarith) B.T a hp
    exact hh.trans ((mul_le_mul_of_nonneg_left hB.T (by linarith)).trans_eq (by ring))
  refine ⟨hv0, hvq, ?_, ?_⟩
  · change ‖(f-W.v0 • a).val‖ ≤ _
    exact (norm_sub_le _ _).trans
      (budget_merge 24 hK hE hf (newtonBudget_smul_left_weight hK hv0 ha) (by decide) (by decide))
  · change ‖-(B.T+W.vq • a).val‖ ≤ _
    rw [norm_neg]
    exact (norm_add_le _ _).trans (budget_merge_pow 14 hK hT (smul_pow_bound hK hvq ha) (by decide) (by decide))

theorem direction0_budget {s K E : ℝ} (hK : 2 ≤ K) (hE : 0 ≤ E)
    (S : NewtonSlowReduction (NewtonAnalytic s)) (W : NewtonTangentReduction (NewtonAnalytic s))
    (hS : NewtonSlowBudget S K E) (hW : NewtonTangentBudget W K E)
    (y0 yv t0 : NewtonAnalytic s) (hy0 : ‖y0.val‖ ≤ K^8*E)
    (hyv : ‖yv.val‖ ≤ K^9) (ht0 : ‖t0.val‖ ≤ K^26*E) :
    newtonDirectionSize (direction0 S W y0 yv t0) ≤ K^26*E := by
  apply (newtonDirectionSize_le _ _).2
  refine ⟨?_, ?_, ht0, ?_, lift_weight hK hE hW.v0 (by decide)⟩
  · change ‖(S.fast0+W.v0 • S.fastv).val‖ ≤ _
    exact lift_weight hK hE ((norm_add_le _ _).trans
      (budget_merge 18 hK hE hS.fast0 (newtonBudget_smul_left_weight hK hW.v0 hS.fastv) (by decide) (by decide))) (by decide)
  · change ‖(y0+W.v0 • yv).val‖ ≤ _
    exact lift_weight hK hE ((norm_add_le _ _).trans
      (budget_merge 21 hK hE hy0 (newtonBudget_smul_left_weight hK hW.v0 hyv) (by decide) (by decide))) (by decide)
  · change ‖S.m0+W.v0*S.mv‖ ≤ _
    have hp : ‖W.v0*S.mv‖ ≤ K^(12+4)*E := by
      rw [norm_mul, mul_comm, add_comm 12 4]
      exact budget_product hK (norm_nonneg _) (norm_nonneg _) hS.mv hW.v0
    exact lift_weight hK hE ((norm_add_le _ _).trans
      (budget_merge 16 hK hE hS.m0 hp (by decide) (by decide))) (by decide)

theorem directionq_budget {s K E : ℝ} (hK : 2 ≤ K)
    (S : NewtonSlowReduction (NewtonAnalytic s)) (W : NewtonTangentReduction (NewtonAnalytic s))
    (hS : NewtonSlowBudget S K E) (hW : NewtonTangentBudget W K E)
    (yv tq : NewtonAnalytic s) (hyv : ‖yv.val‖ ≤ K^9) (htq : ‖tq.val‖ ≤ K^16) :
    newtonDirectionSize (directionq S W yv tq) ≤ K^16 := by
  apply (newtonDirectionSize_le _ _).2
  refine ⟨?_, ?_, htq, ?_, lift_power hK hW.vq (by decide)⟩
  · exact lift_power hK (smul_pow_bound hK hW.vq hS.fastv) (by decide)
  · change ‖(W.vq • yv+1).val‖ ≤ _
    exact lift_power hK ((norm_add_le _ _).trans
      (budget_merge_pow 11 hK (smul_pow_bound hK hW.vq hyv)
        (show ‖(1 : NewtonAnalytic s).val‖ ≤ K^0 by simpa only [pow_zero] using newtonBudget_one)
        (by decide) (by decide))) (by decide)
  · change ‖W.vq*S.mv‖ ≤ _
    have hp : ‖W.vq*S.mv‖ ≤ K^(2+4) := by
      rw [norm_mul]
      simpa only [mul_one] using budget_product hK (norm_nonneg S.mv) (norm_nonneg W.vq) hW.vq
        (show ‖S.mv‖ ≤ K^4*1 by simpa only [mul_one] using hS.mv)
    exact lift_power hK hp (by decide)

#print axioms reduceSlow_budget
#print axioms reduceTangent_budget
#print axioms direction0_budget
#print axioms directionq_budget

end
end CoupledNewtonData
end BasinCrisis
