import Witness.LanfordWienerQuadratic
import Witness.LanfordVariationCalculus
import Witness.LanfordUniformVariation
import Witness.LanfordQuantitativeChart
import Witness.LanfordActualExpandingCurve

namespace FeigenbaumTangency
noncomputable section
open scoped BigOperators NNReal

theorem wienerSecondRate_tsum_eq {R : ℝ} (hR₀ : 0≤R) (hR : R<1) :
    ∑' n, wienerSecondRate R n = 2/(1-R)^3 := by
  have hr : ‖R‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hR₀]
  have h (n : ℕ) : 2 * (n+2).choose 2 = (n+1)*(n+2) := by
    have he := Nat.choose_mul_factorial_mul_factorial (show 2≤n+2 by omega)
    rw [Nat.add_sub_cancel,show Nat.factorial 2=2 from rfl,
      show Nat.factorial (n+2)=(n+2)*((n+1)*Nat.factorial n) by
        rw [Nat.factorial_succ,Nat.factorial_succ]] at he
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
    simpa only [Nat.mul_comm 2 ((n+2).choose 2), ← Nat.mul_assoc,
      Nat.mul_comm (n+2) (n+1)] using he
  have hf (n : ℕ) : wienerSecondRate R n = 2*((n+2).choose 2 : ℝ)*R^n := by
    unfold wienerSecondRate
    congr 1
    exact_mod_cast (h n).symm
  simp_rw [hf,mul_assoc,tsum_mul_left,tsum_choose_mul_geometric_of_norm_lt_one 2 hr]
  norm_num [div_eq_mul_inv]

theorem wienerTail_sum_le_norm (f : WienerCoeffs) :
    (∑' n, |f (n+1)|) ≤ ‖f‖ := by
  rw [wiener_norm_tail_eq f]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem wienerComp_pair_variation
    {H K Z W : WienerCoeffs} {R C D d : ℝ}
    (hK : ‖K‖≤2) (hHK : ‖H-K‖≤d) (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1)
    (hD : LanfordVariation Z W C D) :
    LanfordVariation (wienerComp H Z) (wienerComp K W) 2 (d+(2/(1-R))*D) := by
  refine ⟨(wienerComp_norm_le _ _ (hW.trans hR.le)).trans hK,?_⟩
  refine (wienerComp_reference_variation hZ hW hR).trans (add_le_add hHK ?_)
  have h := div_nonneg (by norm_num : 0≤(1:ℝ)) (sub_nonneg.mpr hR.le)
  apply mul_le_mul _ hD.dn (norm_nonneg _) (by positivity [sub_pos.mpr hR])
  calc
    (1/(1-R))*(∑' n, |K (n+1)|) ≤ (1/(1-R))*2 :=
      mul_le_mul_of_nonneg_left ((wienerTail_sum_le_norm K).trans hK) h
    _ = _ := by ring

theorem wienerCompInnerDerivative_pair_variation
    {H K Z W : WienerCoeffs} {R C D d : ℝ}
    (hK : ‖K‖≤2) (hHK : ‖H-K‖≤d) (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1)
    (hD : LanfordVariation Z W C D) :
    LanfordVariation (wienerCompInnerDerivative H Z) (wienerCompInnerDerivative K W)
      (2/(1-R)) ((1/(1-R))*d+(4/(1-R)^3)*D) := by
  have h0 : 0≤R := (norm_nonneg _).trans hZ
  have hi : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  have hNorm {F X : WienerCoeffs} (hX : ‖X‖≤R) :
      ‖wienerCompInnerDerivative F X‖ ≤ (1/(1-R))*‖F‖ :=
    (wienerCompInnerDerivative_norm_le hX hR).trans
      (mul_le_mul_of_nonneg_left (wienerTail_sum_le_norm F) hi)
  have hBound : (1/(1-R))*2 = 2/(1-R) := by ring
  refine ⟨((hNorm hW).trans (mul_le_mul_of_nonneg_left hK hi)).trans_eq hBound,?_⟩
  have h1 : ‖wienerCompInnerDerivative H Z-wienerCompInnerDerivative K Z‖ ≤
      (1/(1-R))*d := by
    rw [←wienerCompInnerDerivative_sub_outer (hZ.trans_lt hR)]
    exact (hNorm hZ).trans (mul_le_mul_of_nonneg_left hHK hi)
  have h2 := wienerCompInnerDerivative_inner_lipschitz (H:=K) hZ hW hR
  rw [wienerSecondRate_tsum_eq h0 hR] at h2
  have h3 : (2/(1-R)^3)*2 = 4/(1-R)^3 := by ring
  have h4 := (mul_le_mul_of_nonneg_left hK
    (by positivity [sub_pos.mpr hR] : 0≤2/(1-R)^3)).trans_eq h3
  have h5 := norm_sub_le_norm_sub_add_norm_sub (wienerCompInnerDerivative H Z)
    (wienerCompInnerDerivative K Z) (wienerCompInnerDerivative K W)
  exact h5.trans (add_le_add h1 (h2.trans
    (mul_le_mul h4 hD.dn (norm_nonneg _) (by positivity [sub_pos.mpr hR]))))

theorem wienerComp_unit_direction_pair_variation
    {η Z W : WienerCoeffs} {R C D : ℝ}
    (hη : ‖η‖≤1) (hZ : ‖Z‖≤R) (hW : ‖W‖≤R) (hR : R<1)
    (hD : LanfordVariation Z W C D) :
    LanfordVariation (wienerComp η Z) (wienerComp η W) 1 (D/(1-R)) := by
  have hp : 0≤1/(1-R) := by positivity [sub_pos.mpr hR]
  have hTail := (wienerTail_sum_le_norm η).trans hη
  refine ⟨(wienerComp_norm_le _ _ (hW.trans hR.le)).trans hη,?_⟩
  have h0 := wienerComp_inner_sub_norm_le (H:=η) hZ hW hR
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hTail hp) hD.dn (norm_nonneg _) (by simpa only [mul_one] using hp)
  exact (h0.trans h1).trans_eq (by ring)

theorem lanfordWeight_sub_for_modulus (p q : WienerCoeffs) :
    lanfordWeight (p-q)=lanfordWeight p-lanfordWeight q := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [lanfordWeight_zero,lp.coeFn_sub,Pi.sub_apply]; ring
  | succ n => simp only [lanfordWeight_tail,lp.coeFn_sub,Pi.sub_apply]

theorem lanfordWeight_norm_for_modulus (p : WienerCoeffs) : ‖lanfordWeight p‖≤10*‖p‖ := by
  rw [wiener_norm_tail_eq (lanfordWeight p),wiener_norm_tail_eq p,lanfordWeight_zero]
  simp_rw [lanfordWeight_tail]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  have h : 0≤∑' n, |p (n+1)| := tsum_nonneg (fun _ => abs_nonneg _)
  linarith only [h]

set_option maxHeartbeats 1400000 in
/-- The two scales, two infinite substitutions, reciprocal and bounded
division have an explicit pairwise derivative bound in the exact domain. -/
theorem lanfordReturnDerivative_action_variation
    {p q v : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hv : ‖v‖≤1) :
    ‖lanfordReturnDerivative p v-lanfordReturnDerivative q v‖≤150000*‖p-q‖ := by
  let d := ‖p-q‖
  have hd0 : 0≤d := norm_nonneg _
  have hd : d≤(1:ℝ)/500 := by
    have ht := dist_triangle p lanfordWeightedCenter q
    rw [dist_comm lanfordWeightedCenter q,dist_eq_norm p q] at ht
    linarith only [ht,Metric.mem_closedBall.mp hp,Metric.mem_closedBall.mp hq]
  have hd2 : d*d≤d/500 :=
    (mul_le_mul_of_nonneg_left hd hd0).trans_eq (by ring)
  let H := lanfordUnweight p
  let K := lanfordUnweight q
  let η := lanfordUnweight v
  let a := lanfordWienerScale H
  let b := lanfordWienerScale K
  let e := η 0
  have hD := lanfordUnweight_domain_of_weighted_dist hp
  have hK := lanfordUnweight_domain_of_weighted_dist hq
  have hKn : ‖K‖≤2 := by
    have h0 := hK.constant_lower
    rw [wiener_norm_tail_eq K,abs_of_nonneg (by linarith only [h0])]
    linarith only [hK.constant_upper,hK.tail_bound]
  have hHK : ‖H-K‖≤d := by
    change ‖lanfordUnweight p-lanfordUnweight q‖≤_
    rw [←unweight_sub]
    exact unweight_norm _
  have hη : ‖η‖≤1 := (unweight_norm _).trans hv
  have he : ‖e‖≤(1:ℝ)/10 := by
    simpa only [Real.norm_eq_abs,e,η] using constantAbsBound_of_norm hv
  have va : LanfordVariation a b ((2:ℝ)/5) (((1:ℝ)/10)*d) := by
    have hs := hK.scale_interval
    have hb : 0≤b := by have hh := hs.1; change _≤b at hh; linarith only [hh]
    refine ⟨by simpa only [Real.norm_eq_abs,abs_of_nonneg hb] using hs.2,?_⟩
    change ‖(lanfordUnweight p 0-1)-(lanfordUnweight q 0-1)‖≤_
    simp only [lanfordUnweight_zero,Real.norm_eq_abs]
    have hh : p 0/10-1-(q 0/10-1)=(p 0-q 0)/10 := by ring
    rw [hh,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    have h := wiener_abs_coeff_le (p-q) 0
    change |p 0-q 0|≤d at h
    linarith only [h]
  have vi : LanfordVariation a⁻¹ b⁻¹ 3 d :=
    (va.inverse (by norm_num : (0:ℝ)<399/1000) hD.scale_interval.1 hK.scale_interval.1).enlarge
      (by norm_num) (by
        apply (div_le_iff₀ (by norm_num)).2
        nlinarith only [hd0])
  have ve := LanfordVariation.constant e he
  have hA : ‖lanfordWienerInput‖≤(7:ℝ)/2 := by
    have h := wienerLine_norm 1 (5/2)
    norm_num at h
    exact h
  have vA := LanfordVariation.constant lanfordWienerInput hA
  have vOne := LanfordVariation.constant (wienerConst 1)
    (show ‖wienerConst 1‖≤(1:ℝ) by rw [wienerMonomial_norm]; norm_num)
  have vTwo := LanfordVariation.constant (2:ℝ) (show ‖(2:ℝ)‖≤2 by norm_num [Real.norm_eq_abs])
  let X := lanfordWienerX1 H
  let X₀ := lanfordWienerX1 K
  let Z := lanfordWienerZ X
  let Z₀ := lanfordWienerZ X₀
  let B := lanfordWienerB H
  let B₀ := lanfordWienerB K
  let Y := lanfordWienerX2 H
  let Y₀ := lanfordWienerX2 K
  let T := lanfordWienerZ Y
  let T₀ := lanfordWienerZ Y₀
  have vX : LanfordVariation X X₀ ((56:ℝ)/100) (((3:ℝ)/10)*d) := by
    have h : LanfordVariation ((a*a) • lanfordWienerInput) ((b*b) • lanfordWienerInput)
        ((56:ℝ)/100) (((3:ℝ)/10)*d) :=
      ((va.scalar_mul va).smul vA).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
    simpa only [lanfordWienerX1,pow_two,X,X₀,H,K,a,b] using h
  have vZ : LanfordVariation Z Z₀ ((1:ℝ)/2) (((12:ℝ)/100)*d) := by
    have h := fixedScale ((2:ℝ)/5) (vX.sub vOne)
    exact ⟨hK.first_argument_norm,h.dn.trans (by norm_num [Real.norm_eq_abs]; ring_nf; exact le_rfl)⟩
  have vH₁ : LanfordVariation (wienerComp H Z) (wienerComp K Z₀) 2 (((3:ℝ)/2)*d) :=
    (wienerComp_pair_variation hKn hHK hD.first_argument_norm hK.first_argument_norm
      (by norm_num) vZ).enlarge le_rfl (by nlinarith only [hd0])
  have vHd₁ : LanfordVariation (wienerCompInnerDerivative H Z) (wienerCompInnerDerivative K Z₀)
      4 (6*d) :=
    (wienerCompInnerDerivative_pair_variation hKn hHK hD.first_argument_norm hK.first_argument_norm
      (by norm_num) vZ).enlarge (by norm_num) (by nlinarith only [hd0])
  have vB : LanfordVariation B B₀ ((3:ℝ)/2) (((3:ℝ)/2)*d) := by
    have h := vOne.sub (vX.cauchy_mul vH₁)
    exact ⟨hK.first_output_norm.trans (by norm_num),h.dn.trans (by nlinarith only [hd0,hd2])⟩
  have vY : LanfordVariation Y Y₀ ((9:ℝ)/4) (5*d) :=
    (vB.cauchy_mul vB).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
  have hTR (U : WienerCoeffs) (hU : LanfordWienerDomain U) :
      ‖lanfordWienerZ (lanfordWienerX2 U)‖≤(5:ℝ)/6 :=
    hU.second_argument_norm.trans (by norm_num)
  have vT : LanfordVariation T T₀ ((5:ℝ)/6) (2*d) := by
    have h := fixedScale ((2:ℝ)/5) (vY.sub vOne)
    exact ⟨hTR K hK,h.dn.trans (by norm_num [Real.norm_eq_abs]; ring_nf; exact le_rfl)⟩
  have vH₂ : LanfordVariation (wienerComp H T) (wienerComp K T₀) 2 (25*d) :=
    (wienerComp_pair_variation hKn hHK (hTR H hD) (hTR K hK)
      (by norm_num) vT).enlarge le_rfl (by ring_nf; exact le_rfl)
  have vHd₂ : LanfordVariation (wienerCompInnerDerivative H T) (wienerCompInnerDerivative K T₀)
      12 (1750*d) :=
    (wienerCompInnerDerivative_pair_variation hKn hHK (hTR H hD) (hTR K hK)
      (by norm_num) vT).enlarge (by norm_num) (by nlinarith only [hd0])
  have vC : LanfordVariation (lanfordWienerSquareAt H Y) (lanfordWienerSquareAt K Y₀) 6 (67*d) :=
    (vOne.sub (vY.cauchy_mul vH₂)).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
  have vE₁ : LanfordVariation (wienerComp η Z) (wienerComp η Z₀) 1 (((1:ℝ)/4)*d) :=
    (wienerComp_unit_direction_pair_variation hη hD.first_argument_norm hK.first_argument_norm
      (by norm_num) vZ).enlarge le_rfl (by
          apply (div_le_iff₀ (by norm_num)).2
          nlinarith only [hd0])
  have vE₂ : LanfordVariation (wienerComp η T) (wienerComp η T₀) 1 (12*d) :=
    (wienerComp_unit_direction_pair_variation hη (hTR H hD) (hTR K hK)
      (by norm_num) vT).enlarge le_rfl (by ring_nf; exact le_rfl)
  let ξ := (2*a*e) • lanfordWienerInput
  let ξ₀ := (2*b*e) • lanfordWienerInput
  have vξ : LanfordVariation ξ ξ₀ ((28:ℝ)/100) (((7:ℝ)/100)*d) :=
    (((vTwo.scalar_mul va).scalar_mul ve).smul vA).enlarge (by norm_num) (by ring_nf; exact le_rfl)
  let D₁ := lanfordWienerSquareTangent H X η ξ
  let D₁₀ := lanfordWienerSquareTangent K X₀ η ξ₀
  have vW₁ : LanfordVariation (wienerMul (wienerCompInnerDerivative H Z) ξ)
      (wienerMul (wienerCompInnerDerivative K Z₀) ξ₀) ((112:ℝ)/100) (2*d) :=
    (vHd₁.cauchy_mul vξ).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
  have vD₁ : LanfordVariation D₁ D₁₀ ((14:ℝ)/10) (((16:ℝ)/10)*d) := by
    exact ((vX.cauchy_mul (vE₁.add (fixedScale ((2:ℝ)/5) vW₁))).add
      (vξ.cauchy_mul vH₁)).neg.enlarge (by norm_num [Real.norm_eq_abs])
      (by norm_num [Real.norm_eq_abs]; nlinarith only [hd0,hd2])
  let ζ := wienerMul B D₁+wienerMul D₁ B
  let ζ₀ := wienerMul B₀ D₁₀+wienerMul D₁₀ B₀
  have vζ : LanfordVariation ζ ζ₀ ((42:ℝ)/10) (((91:ℝ)/10)*d) :=
    ((vB.cauchy_mul vD₁).add (vD₁.cauchy_mul vB)).enlarge (by norm_num)
      (by nlinarith only [hd0,hd2])
  let D₂ := lanfordWienerSquareTangent H Y η ζ
  let D₂₀ := lanfordWienerSquareTangent K Y₀ η ζ₀
  have vW₂ : LanfordVariation (wienerMul (wienerCompInnerDerivative H T) ζ)
      (wienerMul (wienerCompInnerDerivative K T₀) ζ₀) ((504:ℝ)/10) (7500*d) :=
    (vHd₂.cauchy_mul vζ).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
  have vD₂ : LanfordVariation D₂ D₂₀ 57 (7100*d) := by
    exact ((vY.cauchy_mul (vE₂.add (fixedScale ((2:ℝ)/5) vW₂))).add
      (vζ.cauchy_mul vH₂)).neg.enlarge (by norm_num [Real.norm_eq_abs])
      (by norm_num [Real.norm_eq_abs]; nlinarith only [hd0,hd2])
  have vF : LanfordVariation (-e/a^2) (-e/b^2) 1 d := by
    have vF' : LanfordVariation (-(e*a⁻¹*a⁻¹)) (-(e*b⁻¹*b⁻¹)) 1 d :=
      (((ve.scalar_mul vi).scalar_mul vi).neg).enlarge (by norm_num)
        (by nlinarith only [hd0,hd2])
    simpa only [div_eq_mul_inv,pow_two,mul_inv_rev,neg_mul,mul_assoc] using vF'
  let N := a⁻¹ • D₂+(-e/a^2) • lanfordWienerSquareAt H Y
  let N₀ := b⁻¹ • D₂₀+(-e/b^2) • lanfordWienerSquareAt K Y₀
  have vN : LanfordVariation N N₀ 180 (21500*d) :=
    ((vi.smul vD₂).add (vF.smul vC)).enlarge (by norm_num) (by nlinarith only [hd0,hd2])
  have hQ : ‖lanfordWienerDivide N-lanfordWienerDivide N₀‖≤((2:ℝ)/3)*(21500*d) := by
    rw [←lanfordWienerDivideCLM_apply N,←lanfordWienerDivideCLM_apply N₀,
      ←map_sub,lanfordWienerDivideCLM_apply]
    exact (lanfordWienerDivide_norm _).trans (mul_le_mul_of_nonneg_left vN.dn (by norm_num))
  simp only [lanfordReturnDerivative,undoNewtonTangent_eq_returnColumn hD,
    undoNewtonTangent_eq_returnColumn hK]
  change ‖lanfordWeight (lanfordWienerDivide N)-lanfordWeight (lanfordWienerDivide N₀)‖≤_
  rw [← lanfordWeight_sub_for_modulus]
  exact ((lanfordWeight_norm_for_modulus _).trans
    (mul_le_mul_of_nonneg_left hQ (by norm_num))).trans (by nlinarith only [hd0])

/-- Operator-norm control, with the same center-independent constant
on the entire certified closed coefficient ball. -/
theorem lanfordReturnDerivative_variation_le {p q : WienerCoeffs}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hq : q∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000)) :
    ‖lanfordReturnDerivative p-lanfordReturnDerivative q‖≤150000*‖p-q‖ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv => ?_)
  simpa only [ContinuousLinearMap.sub_apply] using
    lanfordReturnDerivative_action_variation hp hq (v:=v) hv.le

/-- An unconditional numerical seed interval for the exact expanding
curve, with coefficient and real endpoint errors and a backward itinerary. -/
theorem exists_lanford_expanding_seed_enclosure :
    ∃ (p : WienerCoeffs), p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) ∧
      lanfordWeightedNewton p=p ∧ lanfordWeightedReturn p=p ∧
      ∃ (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ)
        (Γ : ℝ→WienerCoeffs),
        (7:ℝ)/2≤lam ∧ ell e=1 ∧ lanfordReturnDerivative p e=lam • e ∧
        ell wienerOriginUnit=1 ∧ ‖ell‖≤1 ∧ ‖e‖≤(3:ℝ)/2 ∧
        (∀ v, ell (lanfordReturnDerivative p v)=lam*ell v) ∧
        (∀ v, ell v=0 → ‖wienerTail (lanfordReturnDerivative p v)‖≤((49:ℝ)/50)*‖wienerTail v‖) ∧
        Γ 0=p ∧
        LipschitzOnWith ((7:ℝ≥0)/2) Γ (Metric.closedBall 0 ((1:ℝ)/255001700)) ∧
        ∀ x : ℝ, |x|≤(1:ℝ)/255001700 →
          Γ x∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
          ell (Γ x-p)=x ∧ ‖Γ x-(p+x • e)‖≤446250000*|x|^2 ∧
          |lanfordRealCoeffMap (Γ x) 1-(lanfordRealCoeffMap p 1-x*e 0/10)|≤
            44625000*|x|^2 ∧
          ∃ u : ℕ→WienerCoeffs, u 0=Γ x ∧
            (∀ n, lanfordWeightedReturn (u (n+1))=u n) ∧
            (∀ n, u n∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) ∧
              ‖u n-p‖≤((7:ℝ)/2)*backwardOrbitRate^n*|x|) := by
  obtain ⟨p,hp,_⟩ := existsUnique_lanford_weighted_fixed
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall.mpr hp.1
  have hpFix : lanfordWeightedReturn p=p := by
    unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hp.2]
    apply lp.ext
    funext n
    cases n with
    | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
    | succ n => rw [lanfordWeight_tail,lanfordUnweight_tail]
  obtain ⟨ell,e,lam,h0,he,ψ,hLam,hAe,hL,hE,hEll,hTail,hC,hJ,hψ0,_,hψL,hψQ,hOrbit⟩ :=
    exists_lanford_quantitative_backward_graph hpB hp.2 hpFix (M:=150000) (by norm_num)
      (fun q hq => lanfordReturnDerivative_variation_le hq hpB)
  let C := wienerStableChart ell e h0 he
  let Γ := fun x : ℝ => p+C.symm (x,ψ x)
  have hRad : lanfordQuantitativeGraphRadius 150000=((1:ℝ)/255001700) := by
    unfold lanfordQuantitativeGraphRadius
    rw [min_eq_right (by norm_num)]
    norm_num
  have hAxis (x : ℝ) : C.symm (x,0)=x • e := by
    rw [show C=wienerStableChart ell e h0 he from rfl,wienerStableChart_symm_apply,map_zero,add_zero]
  have hΓ0 : Γ 0=p := by simp only [Γ,hψ0,hAxis,zero_smul,add_zero]
  have hΓL : LipschitzOnWith ((7:ℝ≥0)/2) Γ (Metric.closedBall 0 ((1:ℝ)/255001700)) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    have hxy := (lipschitzOnWith_iff_norm_sub_le.mp hψL)
      (by simpa only [hRad] using hx) (by simpa only [hRad] using hy)
    have ht : ‖((x,ψ x) : LanfordStablePoint)-(y,ψ y)‖≤‖x-y‖ := by
      change ‖(x-y,ψ x-ψ y)‖≤_
      rw [Prod.norm_def]
      exact max_le le_rfl (by simpa only [NNReal.coe_one,one_mul] using hxy)
    change ‖p+C.symm (x,ψ x)-(p+C.symm (y,ψ y))‖≤_
    rw [add_sub_add_left_eq_sub,←map_sub]
    exact ((C.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hJ ht (norm_nonneg _) (by norm_num))).trans_eq (by norm_num)
  refine ⟨p,hpB,hp.2,hpFix,ell,e,lam,Γ,hLam,he,hAe,h0,hL,hE,hEll,hTail,hΓ0,hΓL,fun x hx => ?_⟩
  have hxr : |x|≤lanfordQuantitativeGraphRadius 150000 := by rwa [hRad]
  obtain ⟨z,hz,hzR,hzN⟩ := hOrbit x hxr
  have hBall (n : ℕ) : p+C.symm (z n)∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000) := by
    apply lanford_quantitative_chart_ball hpB hp.2 hJ
    have hr : backwardOrbitRate^n≤1 := pow_le_one₀ (by norm_num [backwardOrbitRate])
      (by norm_num [backwardOrbitRate])
    exact (hzN n).trans (((mul_le_mul_of_nonneg_right hr (abs_nonneg x)).trans_eq
      (one_mul _)).trans (hx.trans (by norm_num)))
  have hErr : ‖Γ x-(p+x • e)‖≤446250000*|x|^2 := by
    have hd : Γ x-(p+x • e)=C.symm ((0:ℝ),ψ x) := by
      change p+C.symm (x,ψ x)-(p+x • e)=_
      rw [← hAxis x,add_sub_add_left_eq_sub,←map_sub]
      congr 1
      exact Prod.ext (sub_self x) (sub_zero (ψ x))
    rw [hd]
    refine (C.symm.toContinuousLinearMap.le_opNorm ((0:ℝ),ψ x)).trans ?_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (mul_le_mul hJ (hψQ x hxr) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hHead :
      |lanfordRealCoeffMap (Γ x) 1-(lanfordRealCoeffMap p 1-x*e 0/10)|≤
        44625000*|x|^2 := by
    simp only [lanfordRealCoeffMap_endpoint]
    have hEq : (1-(Γ x) 0/10)-(1-p 0/10-x*e 0/10) =
        -((Γ x-(p+x • e)) 0)/10 := by
      simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,
        lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hEq,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
    exact (div_le_div_of_nonneg_right ((wiener_abs_coeff_le _ 0).trans hErr)
      (by norm_num)).trans_eq (by ring)
  refine ⟨by simpa only [hz,Γ] using hBall 0,?_,hErr,hHead,?_⟩
  · change ell (p+C.symm (x,ψ x)-p)=x
    rw [add_sub_cancel_left]
    have hh := congrArg Prod.fst (C.apply_symm_apply (x,ψ x))
    change (C (C.symm (x,ψ x))).1=x at hh
    rw [show C=wienerStableChart ell e h0 he from rfl,wienerStableChart_apply] at hh
    exact hh
  · refine ⟨fun n => p+C.symm (z n),by change p+C.symm (z 0)=Γ x; rw [hz],?_,fun n => ⟨hBall n,?_⟩⟩
    · intro n
      have hn := congrArg (fun w : LanfordStablePoint => p+C.symm w) (hzR n)
      change p+C.symm (z n)=
        p+C.symm (C (lanfordWeightedReturn (p+C.symm (z (n+1)))-p)) at hn
      rw [C.symm_apply_apply,add_sub_cancel] at hn
      exact hn.symm
    · rw [add_sub_cancel_left]
      exact ((C.symm.toContinuousLinearMap.le_opNorm (z n)).trans
        (mul_le_mul hJ (hzN n) (norm_nonneg _) (by norm_num))).trans_eq (by ring)

#print axioms wienerSecondRate_tsum_eq
#print axioms wienerComp_pair_variation
#print axioms wienerCompInnerDerivative_pair_variation
#print axioms wienerComp_unit_direction_pair_variation
#print axioms lanfordWeight_sub_for_modulus
#print axioms lanfordWeight_norm_for_modulus
#print axioms lanfordReturnDerivative_action_variation
#print axioms lanfordReturnDerivative_variation_le
#print axioms exists_lanford_expanding_seed_enclosure
end
end FeigenbaumTangency
