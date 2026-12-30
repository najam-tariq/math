import Witness.LanfordAffineForwardTube

namespace FeigenbaumTangency
noncomputable section
namespace LanfordGrid

def argBallAt (k : ℕ) (a : Ball) : Ball :=
  (a.add (Ball.exact [-unit])).scale k 2 5

theorem argBallAt_sound (k : ℕ) {a : Ball} {x : WienerCoeffs} (h : a.Encloses x) :
    (argBallAt k a).Encloses (lanfordWienerZ x) := by
  have h' := Ball.scale_sound k 2 (by decide : (0:ℤ)<5) (Ball.add_sound h exact_neg_one_sound)
  simpa only [argBallAt,lanfordWienerZ,Int.cast_ofNat,wienerMonomial_neg,sub_eq_add_neg,wienerConst]
    using h'

/-- The same directed operations with a freely chosen polynomial cap. -/
def ForwardGridTube.firstAt (t : ForwardGridTube) (k : ℕ) : Ball :=
  (inputBall.scaleUncertain k t.a unit t.aError).scaleUncertain k t.a unit t.aError

def ForwardGridTube.squareValueAt (t : ForwardGridTube) (k : ℕ) (x : Ball) : Ball :=
  (Ball.exact [unit]).add ((x.mul k (t.input.compUncertain k (argBallAt k x))).scale k (-1) 1)

def ForwardGridTube.middleAt (t : ForwardGridTube) (k : ℕ) : Ball := t.squareValueAt k (t.firstAt k)

def ForwardGridTube.secondAt (t : ForwardGridTube) (k : ℕ) : Ball := (t.middleAt k).mul k (t.middleAt k)

def ForwardGridTube.valueAt (t : ForwardGridTube) (k : ℕ) : Ball :=
  ((Ball.exact [unit]).add
    ((t.squareValueAt k (t.secondAt k)).scaleUncertain k unit t.a t.invError)).divide

def ForwardGridTube.firstTangentAt (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  (inputBall.scale k (2*v.getD 0 0) unit).scaleUncertain k t.a unit t.aError

def ForwardGridTube.squareTangentAt (t : ForwardGridTube) (k : ℕ) (v : Row) (x dx : Ball) (K : ℤ) : Ball :=
  let z := argBallAt k x
  let d := (t.input.innerDerivativeUncertain k z K).mul k dx
  let b := (Ball.exact v).compUncertain k z |>.add (d.scale k 2 5)
  let c := (x.mul k b).add (dx.mul k (t.input.compUncertain k z))
  c.scale k (-1) 1

def ForwardGridTube.middleTangentAt (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  t.squareTangentAt k v (t.firstAt k) (t.firstTangentAt k v) 3

def ForwardGridTube.secondTangentAt (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  ((t.middleAt k).mul k (t.middleTangentAt k v)).scale k 2 1

def ForwardGridTube.tangentAt (t : ForwardGridTube) (k : ℕ) (v : Row) : Ball :=
  let u := t.squareTangentAt k v (t.secondAt k) (t.secondTangentAt k v) 4
  let q := (t.squareValueAt k (t.secondAt k)).scale k (-(v.getD 0 0)) unit
  ((u.scaleUncertain k unit t.a t.invError).add
    (q.scaleUncertain k (unit*unit) (t.a*t.a) t.invSqError)).divide

def ForwardGridTube.columnSizeAt (t : ForwardGridTube) (k : ℕ) (j : ℕ) : ℤ :=
  (t.tangentAt k (basisRow j)).weightedSize

def ForwardGridTube.directionErrorAt (t : ForwardGridTube) (k : ℕ) (v v' : Row) : ℤ :=
  ((t.tangentAt k v).add (Ball.exact (scaleRaw (-1) v'))).weightedSize

/-- A direct scalar margin replaces the blanket radius restriction.
All other guard inequalities are tested with the chosen cap. -/
structure ForwardGridTube.WideGuards (t : ForwardGridTube) (k : ℕ) : Prop where
  scale_input : 29*unit ≤ 100*t.a-10*t.error
  scale_center : 29*unit ≤ 100*t.a
  outer : t.input.size≤3*unit
  first : (t.firstAt k).size≤unit
  middle : (t.middleAt k).size≤2*unit
  inner₁ : 100*(argBallAt k (t.firstAt k)).size≤51*unit
  inner₂ : 4*(argBallAt k (t.secondAt k)).size≤3*unit

theorem ForwardGridTube.scales_lower_at {t : ForwardGridTube} {p : WienerCoeffs} {k : ℕ}
    (hp : t.Contains p) (h : t.WideGuards k) :
    (29:ℝ)/100≤lanfordWienerScale (lanfordUnweight p) ∧ (29:ℝ)/100≤(t.a:ℝ)/(unit:ℝ) := by
  have hi : (29:ℝ)*(unit:ℝ)≤100*(t.a:ℝ)-10*(t.error:ℝ) := by exact_mod_cast h.scale_input
  have hc : (29:ℝ)*(unit:ℝ)≤100*(t.a:ℝ) := by exact_mod_cast h.scale_center
  have hi' := div_le_div_of_nonneg_right hi unitR_pos.le
  have hc' := div_le_div_of_nonneg_right hc unitR_pos.le
  rw [sub_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,div_self unitR_pos.ne',mul_one] at hi'
  rw [mul_div_assoc,mul_div_assoc,div_self unitR_pos.ne',mul_one] at hc'
  exact ⟨by linarith only [hi',(abs_le.mp (t.scale_difference hp)).1],by linarith only [hc']⟩

theorem ForwardGridTube.scalars_sound_at {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) :
    let a := lanfordWienerScale (lanfordUnweight p)
    |a-(t.a:ℝ)/(unit:ℝ)|≤(t.aError:ℝ)/(unit:ℝ) ∧
    |a⁻¹-(unit:ℝ)/(t.a:ℝ)|≤(t.invError:ℝ)/(unit:ℝ) ∧
    |(a^2)⁻¹-(((unit*unit:ℤ):ℝ)/((t.a*t.a:ℤ):ℝ))|≤(t.invSqError:ℝ)/(unit:ℝ) := by
  let a := lanfordWienerScale (lanfordUnweight p)
  let c := (t.a:ℝ)/(unit:ℝ)
  let ρ := (t.error:ℝ)/(unit:ℝ)
  have hρ : 0≤ρ := (norm_nonneg _).trans hp
  have hDiff : |a-c|≤ρ/10 := t.scale_difference hp
  obtain ⟨ha,hc⟩ := t.scales_lower_at hp h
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

theorem ForwardGridTube.a_pos_at {t : ForwardGridTube} {k : ℕ} (h : t.WideGuards k) : 0<t.a := by
  have hu := unit_pos
  have hl := h.scale_center
  omega

theorem ForwardGridTube.first_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) :
    (t.firstAt k).Encloses (lanfordWienerX1 (lanfordUnweight p)) := by
  have ha := (t.scalars_sound_at hp h).1
  have hh := Ball.scaleUncertain_sound k t.a unit_pos
    (Ball.scaleUncertain_sound k t.a unit_pos inputBall_sound ha) ha
  simpa only [ForwardGridTube.firstAt,lanfordWienerX1,pow_two,smul_smul] using hh

theorem ForwardGridTube.squareValue_at_sound {t : ForwardGridTube} {k : ℕ} {p x : WienerCoeffs} {X : Ball}
    (hp : t.Contains p) (hx : X.Encloses x) (hg : ‖lanfordWienerZ x‖≤1) :
    (t.squareValueAt k X).Encloses (lanfordWienerSquareAt (lanfordUnweight p) x) := by
  have hc := Ball.compUncertain_sound k (t.input_sound hp) (argBallAt_sound k hx) hg
  have hm := Ball.mul_sound k hx hc
  have hs := Ball.add_sound exact_one_sound (Ball.scale_sound k (-1) (by decide : (0:ℤ)<1) hm)
  simpa only [ForwardGridTube.squareValueAt,lanfordWienerSquareAt,lanfordWienerZ,Int.cast_neg,
    Int.cast_one,div_one,neg_one_smul,sub_eq_add_neg] using hs

theorem ForwardGridTube.middle_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) : (t.middleAt k).Encloses (lanfordWienerB (lanfordUnweight p)) :=
  t.squareValue_at_sound (k:=k) hp (t.first_at_sound hp h)
    ((Ball.firstGuard_norm (argBallAt_sound k (t.first_at_sound hp h)) h.inner₁).trans (by norm_num))

theorem ForwardGridTube.second_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) : (t.secondAt k).Encloses (lanfordWienerX2 (lanfordUnweight p)) :=
  Ball.mul_sound k (t.middle_at_sound hp h) (t.middle_at_sound hp h)

theorem ForwardGridTube.domain_at {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) : LanfordForwardDomain (lanfordUnweight p) := by
  have hh := (t.scales_lower_at hp h).1
  exact ⟨ne_of_gt ((by norm_num : (0:ℝ)<29/100).trans_le hh),
    (Ball.firstGuard_norm (argBallAt_sound k (t.first_at_sound hp h)) h.inner₁).trans_lt (by norm_num),
    (Ball.secondGuard_norm (argBallAt_sound k (t.second_at_sound hp h)) h.inner₂).trans_lt (by norm_num)⟩

theorem ForwardGridTube.value_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) :
    (t.valueAt k).Encloses (lanfordWienerReturn (lanfordUnweight p)) := by
  have hZ := Ball.secondGuard_norm (argBallAt_sound k (t.second_at_sound hp h)) h.inner₂
  have hc := t.squareValue_at_sound (k:=k) hp (t.second_at_sound hp h) (hZ.trans (by norm_num))
  have hh := Ball.scaleUncertain_sound k unit (t.a_pos_at h) hc (t.scalars_sound_at hp h).2.1
  exact Ball.divide_sound (Ball.add_sound exact_one_sound hh)

theorem ForwardGridTube.firstTangent_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) (v : Row) :
    (t.firstTangentAt k v).Encloses
      ((2*lanfordWienerScale (lanfordUnweight p)*coeffs v unit 0) • lanfordWienerInput) := by
  have hs := Ball.scale_sound k (2*v.getD 0 0) unit_pos inputBall_sound
  have hh := Ball.scaleUncertain_sound k t.a unit_pos hs (t.scalars_sound_at hp h).1
  have he : (((2*v.getD 0 0:ℤ):ℝ)/(unit:ℝ))=2*coeffs v unit 0 := by
    rw [coeffs_apply]
    push_cast
    ring
  rw [he,smul_smul,show lanfordWienerScale (lanfordUnweight p)*(2*coeffs v unit 0)=
    2*lanfordWienerScale (lanfordUnweight p)*coeffs v unit 0 by ring] at hh
  exact hh

theorem ForwardGridTube.squareTangent_at_sound {t : ForwardGridTube} {k : ℕ} {p x dx : WienerCoeffs}
    {X D : Ball} {R : ℝ} {K : ℤ}
    (hp : t.Contains p) (v : Row) (hx : X.Encloses x) (hd : D.Encloses dx)
    (hZ : ‖lanfordWienerZ x‖≤R) (hR : R<1) (hK : 1/(1-R)≤(K:ℝ)) :
    (t.squareTangentAt k v X D K).Encloses
      (lanfordWienerSquareTangent (lanfordUnweight p) x (coeffs v unit) dx) := by
  have hA := t.input_sound hp
  have hZB := argBallAt_sound k hx
  have hP := Ball.innerDerivativeUncertain_sound k hA hZB hZ hR hK
  have hD := Ball.mul_sound k hP hd
  have hV := Ball.compUncertain_sound k (Ball.exact_sound v) hZB (hZ.trans hR.le)
  have hB := Ball.add_sound hV (Ball.scale_sound k 2 (by decide : (0:ℤ)<5) hD)
  have hH := Ball.compUncertain_sound k hA hZB (hZ.trans hR.le)
  have hC := Ball.add_sound (Ball.mul_sound k hx hB) (Ball.mul_sound k hd hH)
  have hr := Ball.scale_sound k (-1) (by decide : (0:ℤ)<1) hC
  simpa only [ForwardGridTube.squareTangentAt,lanfordWienerSquareTangent,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,div_one,neg_one_smul] using hr

theorem ForwardGridTube.tangent_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) (v : Row) :
    (t.tangentAt k v).Encloses (lanfordWienerReturnTangent (lanfordUnweight p) (coeffs v unit)) := by
  let H := lanfordUnweight p
  let η := coeffs v unit
  let a := lanfordWienerScale H
  let ξ := (2*a*η 0) • lanfordWienerInput
  let B := lanfordWienerB H
  let dB := lanfordWienerSquareTangent H (lanfordWienerX1 H) η ξ
  let ζ := wienerMul B dB+wienerMul dB B
  have hs₁ := t.first_at_sound hp h
  have hZ₁ := Ball.firstGuard_norm (argBallAt_sound k hs₁) h.inner₁
  have hdB : (t.middleTangentAt k v).Encloses dB :=
    t.squareTangent_at_sound (k:=k) hp v hs₁ (t.firstTangent_at_sound hp h v) hZ₁ (by norm_num) (by norm_num)
  have hB : (t.middleAt k).Encloses B := t.middle_at_sound hp h
  have hζ : (t.secondTangentAt k v).Encloses ζ := by
    have hh := Ball.scale_sound k 2 (by decide : (0:ℤ)<1) (Ball.mul_sound k hB hdB)
    change (t.secondTangentAt k v).Encloses (wienerMul B dB+wienerMul dB B)
    rw [wienerMul_comm dB B,←two_smul ℝ]
    simpa only [ForwardGridTube.secondTangentAt,Int.cast_ofNat,Int.cast_one,div_one] using hh
  have hs₂ := t.second_at_sound hp h
  have hZ₂ := Ball.secondGuard_norm (argBallAt_sound k hs₂) h.inner₂
  have hC := t.squareValue_at_sound (k:=k) hp hs₂ (hZ₂.trans (by norm_num))
  have hdC := t.squareTangent_at_sound (k:=k) (K:=4) hp v hs₂ hζ hZ₂ (by norm_num) (by norm_num)
  have hn := Ball.scaleUncertain_sound k unit (t.a_pos_at h) hdC (t.scalars_sound_at hp h).2.1
  have he := Ball.scale_sound k (-(v.getD 0 0)) unit_pos hC
  have hq := Ball.scaleUncertain_sound k (unit*unit) (mul_pos (t.a_pos_at h) (t.a_pos_at h)) he
    (t.scalars_sound_at hp h).2.2
  have hF := Ball.divide_sound (Ball.add_sound hn hq)
  have hη : ((-(v.getD 0 0):ℤ):ℝ)/(unit:ℝ)= -η 0 := by
    rw [Int.cast_neg,neg_div]
    change _= -(coeffs v unit 0)
    rw [coeffs_apply]
  rw [hη,smul_smul,mul_comm ((a^2)⁻¹),←div_eq_mul_inv] at hF
  exact hF

theorem ForwardGridTube.columnSize_at_sound {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) (j : ℕ) :
    ‖fderiv ℝ lanfordWeightedReturn p (wienerMonomial j 1)‖≤
      (t.columnSizeAt k j:ℝ)/(unit:ℝ) := by
  have hh := Ball.weightedSize_sound (t.tangent_at_sound hp h (basisRow j))
  rw [basisRow_sound] at hh
  rw [lanfordWeightedReturn_fderiv_apply_forward (t.domain_at hp h)]
  exact hh

/-- Sixteen closed integer judgments suffice for a bound on the
derivative throughout the original weighted tube. -/
theorem ForwardGridTube.opNorm_le_at {t : ForwardGridTube} {k : ℕ} {p : WienerCoeffs}
    (hp : t.Contains p) (h : t.WideGuards k) {L : ℤ} (hL : 2≤L)
    (hCols : ∀ j<16, t.columnSizeAt k j≤L*unit) :
    ‖fderiv ℝ lanfordWeightedReturn p‖≤(L:ℝ) := by
  have ha := (t.scales_lower_at hp h).1
  have hX := Ball.guard_norm (k:=1) (t.first_at_sound hp h)
    (by simpa only [one_mul] using h.first)
  have hB := Ball.guard_norm (t.middle_at_sound hp h) h.middle
  have hH := Ball.guard_norm (t.input_sound hp) h.outer
  have hZ₁ := Ball.firstGuard_norm (argBallAt_sound k (t.first_at_sound hp h)) h.inner₁
  have hZ₂ := Ball.secondGuard_norm (argBallAt_sound k (t.second_at_sound hp h)) h.inner₂
  refine lanford_forward_derivative_bound_of_first_sixteen (t.domain_at hp h) ha ?_ ?_ ?_ hZ₁ hZ₂
    (by exact_mod_cast hL) ?_
  · norm_num at hX ⊢; exact hX
  · norm_num at hB ⊢; exact hB
  · norm_num at hH ⊢; exact hH
  · intro j hj
    have hh : (t.columnSizeAt k j:ℝ)≤(L:ℝ)*(unit:ℝ) := by exact_mod_cast hCols j hj
    exact (t.columnSize_at_sound hp h j).trans ((div_le_iff₀ unitR_pos).2 hh)


theorem ForwardGridTube.directionErrorAt_sound {t : ForwardGridTube} {p : WienerCoeffs} {k : ℕ}
    (hp : t.Contains p) (h : t.WideGuards k) (v v' : Row) :
    ‖fderiv ℝ lanfordWeightedReturn p (lanfordWeight (coeffs v unit))-lanfordWeight (coeffs v' unit)‖≤
      (t.directionErrorAt k v v':ℝ)/(unit:ℝ) := by
  have he : coeffs (scaleRaw (-1) v') unit= -(coeffs v' unit) := by
    apply lp.ext
    funext n
    rw [lp.coeFn_neg,Pi.neg_apply,coeffs_apply,coeffs_apply,getD_scaleRaw,Int.cast_mul]
    simp only [Int.cast_neg,Int.cast_one,neg_mul,neg_div,one_mul]
  have hh := Ball.exact_sound (scaleRaw (-1) v')
  rw [he] at hh
  have hT := Ball.add_sound (t.tangent_at_sound hp h v) hh
  have hN := Ball.weightedSize_sound hT
  simp only [←sub_eq_add_neg] at hN
  rw [lanfordWeight_sub_for_modulus] at hN
  rw [lanfordWeightedReturn_fderiv_apply_forward (t.domain_at hp h),lanford_unweight_weight]
  exact hN

theorem ForwardGridTube.affineStep_at_of_grid {t : ForwardGridTube} {w v v' : Row}
    {n k : ℕ} {m L e e' : ℤ} (hm : 0 < m) (hL : 0 ≤ L) (hGuard : t.WideGuards k)
    (hOp : ∀ q, t.Contains q → ‖fderiv ℝ lanfordWeightedReturn q‖≤(L:ℝ))
    (hPoint : Point.StepCheck n t.coeff w)
    (hWide : (Ball.exact v).weightedSize + m*e ≤ m*t.error)
    (hBudget : m*(L*e+10*(Point.value n t.coeff).radius)+t.directionErrorAt k v v' ≤ m*e') :
    LanfordAffineStep t.center (Point.weightedRow v) (Point.weightedRow w) (Point.weightedRow v')
      (1/(m:ℝ)) ((t.error:ℝ)/(unit:ℝ)) ((e:ℝ)/(unit:ℝ)) ((e':ℝ)/(unit:ℝ))
      (L:ℝ) (10*((Point.value n t.coeff).radius:ℝ)/(unit:ℝ))
        ((t.directionErrorAt k v v':ℝ)/(unit:ℝ)) := by
  have hContain (q : WienerCoeffs) (hq : q ∈ Metric.closedBall t.center ((t.error:ℝ)/(unit:ℝ))) :
      t.Contains q := by simpa only [ForwardGridTube.Contains,Metric.mem_closedBall,dist_eq_norm] using hq
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  refine ⟨fun q hq => t.domain_at (hContain q hq) hGuard,
    fun q hq => hOp q (hContain q hq),
    fun q hq => t.directionErrorAt_sound (hContain q hq) hGuard v v',
    hPoint.residual_to n,?_,?_,by exact_mod_cast hL⟩
  · have hv := Ball.weightedSize_sound (Ball.exact_sound v)
    change ‖Point.weightedRow v‖≤((Ball.exact v).weightedSize:ℝ)/(unit:ℝ) at hv
    have hMult : 0 ≤ 1/(m:ℝ) := by positivity
    apply (add_le_add (mul_le_mul_of_nonneg_left hv hMult) (le_rfl : (e:ℝ)/(unit:ℝ)≤_)).trans
    have hh : ((Ball.exact v).weightedSize:ℝ)+(m:ℝ)*(e:ℝ)≤(m:ℝ)*(t.error:ℝ) := by exact_mod_cast hWide
    have hp := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hmR.le) unitR_pos.le
    have hh' : (((Ball.exact v).weightedSize:ℝ)+(m:ℝ)*(e:ℝ))/(m:ℝ)/(unit:ℝ) =
        (1/(m:ℝ))*(((Ball.exact v).weightedSize:ℝ)/(unit:ℝ))+(e:ℝ)/(unit:ℝ) := by
      field_simp [hmR.ne',unitR_pos.ne']
    have hr : (m:ℝ)*(t.error:ℝ)/(m:ℝ)/(unit:ℝ)=(t.error:ℝ)/(unit:ℝ) := by field_simp [hmR.ne',unitR_pos.ne']
    rwa [hh',hr] at hp
  · have hh : (m:ℝ)*((L:ℝ)*(e:ℝ)+10*((Point.value n t.coeff).radius:ℝ))+(t.directionErrorAt k v v':ℝ)
        ≤(m:ℝ)*(e':ℝ) := by exact_mod_cast hBudget
    have hp := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hmR.le) unitR_pos.le
    have hl : ((m:ℝ)*((L:ℝ)*(e:ℝ)+10*((Point.value n t.coeff).radius:ℝ))+(t.directionErrorAt k v v':ℝ))/
        (m:ℝ)/(unit:ℝ)=
        (L:ℝ)*((e:ℝ)/(unit:ℝ))+10*((Point.value n t.coeff).radius:ℝ)/(unit:ℝ)+
          1/(m:ℝ)*((t.directionErrorAt k v v':ℝ)/(unit:ℝ)) := by
      field_simp [hmR.ne',unitR_pos.ne']
    have hr : (m:ℝ)*(e':ℝ)/(m:ℝ)/(unit:ℝ)=(e':ℝ)/(unit:ℝ) := by field_simp [hmR.ne',unitR_pos.ne']
    rwa [hl,hr] at hp


#print axioms ForwardGridTube.scales_lower_at
#print axioms ForwardGridTube.tangent_at_sound
#print axioms ForwardGridTube.opNorm_le_at
#print axioms ForwardGridTube.directionErrorAt_sound
#print axioms ForwardGridTube.affineStep_at_of_grid

end LanfordGrid
end
end FeigenbaumTangency
