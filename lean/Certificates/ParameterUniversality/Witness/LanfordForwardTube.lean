import Witness.LanfordForwardTubeData

namespace FeigenbaumTangency
noncomputable section
namespace LanfordGrid

noncomputable def ForwardGridTube.center (t : ForwardGridTube) : WienerCoeffs :=
  lanfordWeight (coeffs t.coeff unit)

def ForwardGridTube.Contains (t : ForwardGridTube) (p : WienerCoeffs) : Prop :=
  ‖p-t.center‖≤(t.error:ℝ)/(unit:ℝ)

theorem ForwardGridTube.input_sound {t : ForwardGridTube} {p : WienerCoeffs} (hp : t.Contains p) :
    t.input.Encloses (lanfordUnweight p) := by
  change ‖lanfordUnweight p-coeffs t.coeff unit‖≤_
  rw [←lanford_unweight_weight (coeffs t.coeff unit),←unweight_sub]
  exact (unweight_norm _).trans hp

theorem ForwardGridTube.scale_difference {t : ForwardGridTube} {p : WienerCoeffs} (hp : t.Contains p) :
    |lanfordWienerScale (lanfordUnweight p)-(t.a:ℝ)/(unit:ℝ)|≤
      ((t.error:ℝ)/(unit:ℝ))/10 := by
  rw [show t.a=scaleNum t.coeff from rfl,scaleNum_sound,←lanford_unweight_weight (coeffs t.coeff unit),
    lanfordWienerScale,lanfordWienerScale,lanfordUnweight_zero,lanfordUnweight_zero]
  change |(p 0/10-1)-(t.center 0/10-1)|≤_
  rw [show (p 0/10-1)-(t.center 0/10-1)=(p 0-t.center 0)/10 by ring,
    abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
  exact div_le_div_of_nonneg_right ((wiener_abs_coeff_le (p-t.center) 0).trans hp) (by norm_num)

theorem ForwardGridTube.scales_lower {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) :
    (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p) ∧ (29:ℝ)/100≤(t.a:ℝ)/(unit:ℝ) := by
  have hl : 3*(unit:ℝ)≤10*(t.a:ℝ) := by exact_mod_cast h.scale_lower
  have h0 : (3:ℝ)/10≤(t.a:ℝ)/(unit:ℝ) := by
    apply (le_div_iff₀ unitR_pos).2
    linarith only [hl]
  have hr : (5000:ℝ)*(t.error:ℝ)≤(unit:ℝ) := by exact_mod_cast h.radius_upper
  have ht : (t.error:ℝ)/(unit:ℝ)≤(1:ℝ)/5000 := by
    apply (div_le_iff₀ unitR_pos).2
    linarith only [hr]
  exact ⟨by linarith only [ht,h0,(abs_le.mp (t.scale_difference hp)).1],by linarith only [h0]⟩

theorem ForwardGridTube.scalars_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) :
    let a := lanfordWienerScale (lanfordUnweight p)
    |a-(t.a:ℝ)/(unit:ℝ)|≤(t.aError:ℝ)/(unit:ℝ) ∧
    |a⁻¹-(unit:ℝ)/(t.a:ℝ)|≤(t.invError:ℝ)/(unit:ℝ) ∧
    |(a^2)⁻¹-(((unit*unit:ℤ):ℝ)/((t.a*t.a:ℤ):ℝ))|≤(t.invSqError:ℝ)/(unit:ℝ) := by
  let a := lanfordWienerScale (lanfordUnweight p)
  let c := (t.a:ℝ)/(unit:ℝ)
  let ρ := (t.error:ℝ)/(unit:ℝ)
  have hρ : 0≤ρ := (norm_nonneg _).trans hp
  have hDiff : |a-c|≤ρ/10 := t.scale_difference hp
  obtain ⟨ha,hc⟩ := t.scales_lower hp h
  change (29:ℝ)/100≤a at ha
  change (29:ℝ)/100≤c at hc
  have haP : 0<a := by linarith only [ha]
  have hcP : 0<c := by linarith only [hc]
  have hInv : |a⁻¹-c⁻¹|≤12*(ρ/10) := by
    have hh : a⁻¹-c⁻¹=-(a-c)/(a*c) := by field_simp; ring
    rw [hh,abs_div,abs_neg,abs_of_pos (mul_pos haP hcP)]
    have hLow : (841:ℝ)/10000≤a*c := by
      simpa only [show (29:ℝ)/100*(29/100)=841/10000 by norm_num] using
        mul_le_mul ha hc (by norm_num) haP.le
    exact ((div_le_div_of_nonneg_right hDiff (mul_pos haP hcP).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<841/10000) hLow)).trans
        (by rw [div_eq_mul_inv]; norm_num; linarith only [hρ])
  have hInvA : a⁻¹≤(100:ℝ)/29 := by
    exact (inv_anti₀ (by norm_num : (0:ℝ)<29/100) ha).trans_eq (by norm_num)
  have hInvC : c⁻¹≤(100:ℝ)/29 := by
    exact (inv_anti₀ (by norm_num : (0:ℝ)<29/100) hc).trans_eq (by norm_num)
  have hSq : |(a^2)⁻¹-(c^2)⁻¹|≤83*(ρ/10) := by
    rw [←inv_pow,←inv_pow,show (a⁻¹)^2-(c⁻¹)^2=(a⁻¹-c⁻¹)*(a⁻¹+c⁻¹) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤a⁻¹+c⁻¹)]
    have hUpper : a⁻¹+c⁻¹≤(200:ℝ)/29 := by linarith only [hInvA,hInvC]
    exact (mul_le_mul hInv hUpper (by positivity) (by positivity)).trans
      (by linarith only [hρ])
  have hCeil (k : ℤ) :
      (k:ℝ)*(ρ/10)≤(quotientUpper (k*t.error) 10:ℝ)/(unit:ℝ) := by
    have hh := div_le_div_of_nonneg_right (quotientUpper_sound (k*t.error) 10 (by decide)) unitR_pos.le
    convert hh using 1
    push_cast
    dsimp [ρ]
    ring
  have hCi : c⁻¹=(unit:ℝ)/(t.a:ℝ) := by simp only [c,inv_div]
  have hCii : (c^2)⁻¹=(((unit*unit:ℤ):ℝ)/((t.a*t.a:ℤ):ℝ)) := by
    rw [←inv_pow,hCi,div_pow]
    push_cast
    ring
  dsimp only
  rw [←hCi,←hCii]
  have h1 := hCeil 1
  simp only [Int.cast_one,one_mul] at h1
  exact ⟨hDiff.trans h1,hInv.trans (by simpa only [Int.cast_ofNat] using hCeil 12),
    hSq.trans (by simpa only [Int.cast_ofNat] using hCeil 83)⟩

theorem ForwardGridTube.a_pos {t : ForwardGridTube} (h : t.Guards) : 0<t.a := by
  have hu := unit_pos
  have hl := h.scale_lower
  omega

theorem Ball.firstGuard_norm {x : Ball} {u : WienerCoeffs} (hx : x.Encloses u)
    (h : 100*x.size≤51*unit) : ‖u‖≤(51:ℝ)/100 := by
  have hh : (100:ℝ)*(x.size:ℝ)≤51*(unit:ℝ) := by exact_mod_cast h
  refine (Ball.normUpper hx).trans ((div_le_iff₀ unitR_pos).2 ?_)
  change (x.size:ℝ)≤_
  linarith only [hh]

theorem Ball.secondGuard_norm {x : Ball} {u : WienerCoeffs} (hx : x.Encloses u)
    (h : 4*x.size≤3*unit) : ‖u‖≤(3:ℝ)/4 := by
  have hh : (4:ℝ)*(x.size:ℝ)≤3*(unit:ℝ) := by exact_mod_cast h
  refine (Ball.normUpper hx).trans ((div_le_iff₀ unitR_pos).2 ?_)
  change (x.size:ℝ)≤_
  linarith only [hh]

theorem Ball.guard_norm {x : Ball} {u : WienerCoeffs} {k : ℤ} (hx : x.Encloses u)
    (h : x.size≤k*unit) : ‖u‖≤(k:ℝ) := by
  have hh : (x.size:ℝ)≤(k:ℝ)*(unit:ℝ) := by exact_mod_cast h
  exact (Ball.normUpper hx).trans ((div_le_iff₀ unitR_pos).2 hh)

theorem ForwardGridTube.first_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) :
    t.first.Encloses (lanfordWienerX1 (lanfordUnweight p)) := by
  have ha := (t.scalars_sound hp h).1
  have hh := Ball.scaleUncertain_sound cap t.a unit_pos
    (Ball.scaleUncertain_sound cap t.a unit_pos inputBall_sound ha) ha
  simpa only [ForwardGridTube.first,lanfordWienerX1,pow_two,smul_smul] using hh

theorem ForwardGridTube.squareValue_sound {t : ForwardGridTube} {p x : WienerCoeffs} {X : Ball}
    (hp : t.Contains p) (hx : X.Encloses x) (hg : ‖lanfordWienerZ x‖≤1) :
    (t.squareValue X).Encloses (lanfordWienerSquareAt (lanfordUnweight p) x) := by
  have hc := Ball.compUncertain_sound cap (t.input_sound hp) (argBall_sound hx) hg
  have hm := Ball.mul_sound cap hx hc
  have hs := Ball.add_sound exact_one_sound (Ball.scale_sound cap (-1) (by decide : (0:ℤ)<1) hm)
  simpa only [ForwardGridTube.squareValue,lanfordWienerSquareAt,lanfordWienerZ,Int.cast_neg,
    Int.cast_one,div_one,neg_one_smul,sub_eq_add_neg] using hs

theorem ForwardGridTube.middle_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) : t.middle.Encloses (lanfordWienerB (lanfordUnweight p)) :=
  t.squareValue_sound hp (t.first_sound hp h)
    ((Ball.firstGuard_norm (argBall_sound (t.first_sound hp h)) h.inner₁).trans (by norm_num))

theorem ForwardGridTube.second_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) : t.second.Encloses (lanfordWienerX2 (lanfordUnweight p)) :=
  Ball.mul_sound cap (t.middle_sound hp h) (t.middle_sound hp h)

theorem ForwardGridTube.domain {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) : LanfordForwardDomain (lanfordUnweight p) := by
  have hh := (t.scales_lower hp h).1
  exact ⟨ne_of_gt ((by norm_num : (0:ℝ)<29/100).trans_le hh),
    (Ball.firstGuard_norm (argBall_sound (t.first_sound hp h)) h.inner₁).trans_lt (by norm_num),
    (Ball.secondGuard_norm (argBall_sound (t.second_sound hp h)) h.inner₂).trans_lt (by norm_num)⟩

theorem ForwardGridTube.value_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) :
    t.value.Encloses (lanfordWienerReturn (lanfordUnweight p)) := by
  have hZ := Ball.secondGuard_norm (argBall_sound (t.second_sound hp h)) h.inner₂
  have hc := t.squareValue_sound hp (t.second_sound hp h) (hZ.trans (by norm_num))
  have hh := Ball.scaleUncertain_sound cap unit (t.a_pos h) hc (t.scalars_sound hp h).2.1
  exact Ball.divide_sound (Ball.add_sound exact_one_sound hh)

theorem ForwardGridTube.firstTangent_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) (v : Row) :
    (t.firstTangent v).Encloses
      ((2*lanfordWienerScale (lanfordUnweight p)*coeffs v unit 0) • lanfordWienerInput) := by
  have hs := Ball.scale_sound cap (2*v.getD 0 0) unit_pos inputBall_sound
  have hh := Ball.scaleUncertain_sound cap t.a unit_pos hs (t.scalars_sound hp h).1
  have he : (((2*v.getD 0 0:ℤ):ℝ)/(unit:ℝ))=2*coeffs v unit 0 := by
    rw [coeffs_apply]
    push_cast
    ring
  rw [he,smul_smul,show lanfordWienerScale (lanfordUnweight p)*(2*coeffs v unit 0)=
    2*lanfordWienerScale (lanfordUnweight p)*coeffs v unit 0 by ring] at hh
  exact hh

theorem ForwardGridTube.squareTangent_sound {t : ForwardGridTube} {p x dx : WienerCoeffs}
    {X D : Ball} {R : ℝ} {K : ℤ}
    (hp : t.Contains p) (v : Row) (hx : X.Encloses x) (hd : D.Encloses dx)
    (hZ : ‖lanfordWienerZ x‖≤R) (hR : R<1) (hK : 1/(1-R)≤(K:ℝ)) :
    (t.squareTangent v X D K).Encloses
      (lanfordWienerSquareTangent (lanfordUnweight p) x (coeffs v unit) dx) := by
  have hA := t.input_sound hp
  have hZB := argBall_sound hx
  have hP := Ball.innerDerivativeUncertain_sound cap hA hZB hZ hR hK
  have hD := Ball.mul_sound cap hP hd
  have hV := Ball.compUncertain_sound cap (Ball.exact_sound v) hZB (hZ.trans hR.le)
  have hB := Ball.add_sound hV (Ball.scale_sound cap 2 (by decide : (0:ℤ)<5) hD)
  have hH := Ball.compUncertain_sound cap hA hZB (hZ.trans hR.le)
  have hC := Ball.add_sound (Ball.mul_sound cap hx hB) (Ball.mul_sound cap hd hH)
  have hr := Ball.scale_sound cap (-1) (by decide : (0:ℤ)<1) hC
  simpa only [ForwardGridTube.squareTangent,lanfordWienerSquareTangent,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,div_one,neg_one_smul] using hr

theorem ForwardGridTube.tangent_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) (v : Row) :
    (t.tangent v).Encloses (lanfordWienerReturnTangent (lanfordUnweight p) (coeffs v unit)) := by
  let H := lanfordUnweight p
  let η := coeffs v unit
  let a := lanfordWienerScale H
  let ξ := (2*a*η 0) • lanfordWienerInput
  let B := lanfordWienerB H
  let dB := lanfordWienerSquareTangent H (lanfordWienerX1 H) η ξ
  let ζ := wienerMul B dB+wienerMul dB B
  have hs₁ := t.first_sound hp h
  have hZ₁ := Ball.firstGuard_norm (argBall_sound hs₁) h.inner₁
  have hdB : (t.middleTangent v).Encloses dB :=
    t.squareTangent_sound hp v hs₁ (t.firstTangent_sound hp h v) hZ₁ (by norm_num) (by norm_num)
  have hB : t.middle.Encloses B := t.middle_sound hp h
  have hζ : (t.secondTangent v).Encloses ζ := by
    have hh := Ball.scale_sound cap 2 (by decide : (0:ℤ)<1) (Ball.mul_sound cap hB hdB)
    change (t.secondTangent v).Encloses (wienerMul B dB+wienerMul dB B)
    rw [wienerMul_comm dB B,←two_smul ℝ]
    simpa only [ForwardGridTube.secondTangent,Int.cast_ofNat,Int.cast_one,div_one] using hh
  have hs₂ := t.second_sound hp h
  have hZ₂ := Ball.secondGuard_norm (argBall_sound hs₂) h.inner₂
  have hC := t.squareValue_sound hp hs₂ (hZ₂.trans (by norm_num))
  have hdC := t.squareTangent_sound (K:=4) hp v hs₂ hζ hZ₂ (by norm_num) (by norm_num)
  have hn := Ball.scaleUncertain_sound cap unit (t.a_pos h) hdC (t.scalars_sound hp h).2.1
  have he := Ball.scale_sound cap (-(v.getD 0 0)) unit_pos hC
  have hq := Ball.scaleUncertain_sound cap (unit*unit) (mul_pos (t.a_pos h) (t.a_pos h)) he
    (t.scalars_sound hp h).2.2
  have hF := Ball.divide_sound (Ball.add_sound hn hq)
  have hη : ((-(v.getD 0 0):ℤ):ℝ)/(unit:ℝ)= -η 0 := by
    rw [Int.cast_neg,neg_div]
    change _= -(coeffs v unit 0)
    rw [coeffs_apply]
  rw [hη,smul_smul,mul_comm ((a^2)⁻¹),←div_eq_mul_inv] at hF
  exact hF

theorem Ball.weightedSize_sound {a : Ball} {v : WienerCoeffs} (hv : a.Encloses v) :
    ‖lanfordWeight v‖≤(a.weightedSize:ℝ)/(unit:ℝ) := by
  have hr := (lanfordWeight_norm_for_modulus (v-a.rep)).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤10))
  rw [lanfordWeight_sub_for_modulus] at hr
  have hC : ‖lanfordWeight a.rep‖=((mass a.center:ℝ)+9*|((a.center.getD 0 0:ℤ):ℝ)|)/(unit:ℝ) := by
    have hl (z : WienerCoeffs) : ‖lanfordWeight z‖=‖z‖+9*|z 0| := by
      rw [wiener_norm_tail_eq (lanfordWeight z),wiener_norm_tail_eq z,lanfordWeight_zero]
      simp_rw [lanfordWeight_tail]
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤10)]
      ring
    rw [hl,Ball.rep,norm_coeffs _ unit_pos,coeffs_apply,abs_div,abs_of_pos unitR_pos,
      ←mul_div_assoc,←add_div]
  have hA := norm_add_le (lanfordWeight v-lanfordWeight a.rep) (lanfordWeight a.rep)
  rw [sub_add_cancel,hC] at hA
  unfold Ball.weightedSize
  push_cast
  exact (hA.trans (add_le_add hr le_rfl)).trans_eq (by ring)

theorem basisRow_sound (j : ℕ) :
    coeffs (basisRow j) unit=lanfordUnweight (wienerMonomial j 1) := by
  by_cases hj : j=0
  · subst j
    have hU : ((unit/10:ℤ):ℝ)/(unit:ℝ)=(1:ℝ)/10 := by
      have h : 10*(unit/10:ℤ)=unit := by decide
      have hh : (10:ℝ)*((unit/10:ℤ):ℝ)=(unit:ℝ) := by exact_mod_cast h
      apply (div_eq_iff unitR_pos.ne').2
      linarith only [hh]
    apply lp.ext
    funext n
    cases n with
    | zero =>
      simpa only [coeffs_apply,basisRow,if_pos rfl,List.getD_cons_zero,lanfordUnweight_zero,
        wienerMonomial_apply] using hU
    | succ n => simp [basisRow,coeffs_apply,wienerMonomial_apply]
  · apply lp.ext
    funext n
    rw [coeffs_apply,basisRow,if_neg hj]
    have hW : lanfordUnweight (wienerMonomial j 1) n=(wienerMonomial j 1) n := by
      cases n <;> simp [wienerMonomial_apply,Ne.symm hj]
    rw [hW,wienerMonomial_apply]
    by_cases hn : n < j
    · rw [List.getD_append _ _ _ _ (by simpa using hn),List.getD_replicate (0:ℤ) hn,if_neg (by omega)]
      norm_num
    · rw [List.getD_append_right _ _ _ _ (by simpa using le_of_not_gt hn)]
      by_cases he : n=j
      · subst n
        simp [unitR_pos.ne']
      · have hn' : [unit].length≤n-j := by simp; omega
        rw [List.length_replicate,List.getD_eq_default _ _ hn',if_neg he]
        norm_num

theorem ForwardGridTube.columnSize_sound {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) (j : ℕ) :
    ‖fderiv ℝ lanfordWeightedReturn p (wienerMonomial j 1)‖≤
      (t.columnSize j:ℝ)/(unit:ℝ) := by
  have hh := Ball.weightedSize_sound (t.tangent_sound hp h (basisRow j))
  rw [basisRow_sound] at hh
  rw [lanfordWeightedReturn_fderiv_apply_forward (t.domain hp h)]
  exact hh

/-- Sixteen closed integer judgments suffice for a bound on the
derivative throughout the original weighted tube. -/
theorem ForwardGridTube.opNorm_le {t : ForwardGridTube} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.Guards) {L : ℤ} (hL : 2≤L)
    (hCols : ∀ j<16, t.columnSize j≤L*unit) :
    ‖fderiv ℝ lanfordWeightedReturn p‖≤(L:ℝ) := by
  have ha := (t.scales_lower hp h).1
  have hX := Ball.guard_norm (k:=1) (t.first_sound hp h)
    (by simpa only [one_mul] using h.first)
  have hB := Ball.guard_norm (t.middle_sound hp h) h.middle
  have hH := Ball.guard_norm (t.input_sound hp) h.outer
  have hZ₁ := Ball.firstGuard_norm (argBall_sound (t.first_sound hp h)) h.inner₁
  have hZ₂ := Ball.secondGuard_norm (argBall_sound (t.second_sound hp h)) h.inner₂
  refine lanford_forward_derivative_bound_of_first_sixteen (t.domain hp h) ha ?_ ?_ ?_ hZ₁ hZ₂
    (by exact_mod_cast hL) ?_
  · norm_num at hX ⊢; exact hX
  · norm_num at hB ⊢; exact hB
  · norm_num at hH ⊢; exact hH
  · intro j hj
    have hh : (t.columnSize j:ℝ)≤(L:ℝ)*(unit:ℝ) := by exact_mod_cast hCols j hj
    exact (t.columnSize_sound hp h j).trans ((div_le_iff₀ unitR_pos).2 hh)

#print axioms ForwardGridTube.scalars_sound
#print axioms ForwardGridTube.value_sound
#print axioms ForwardGridTube.tangent_sound
#print axioms ForwardGridTube.columnSize_sound
#print axioms ForwardGridTube.opNorm_le

end LanfordGrid
end
end FeigenbaumTangency
