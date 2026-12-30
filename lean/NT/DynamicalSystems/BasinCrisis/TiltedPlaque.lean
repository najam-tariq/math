import NT.DynamicalSystems.BasinCrisis.ReferenceStatistics
import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone

namespace BasinCrisis

open Set Function Real MeasureTheory
open scoped Topology

noncomputable section

def referenceAngleLift (δ ν x θ : ℝ) : ℝ :=
  θ+ν+(δ/(2*π))*(sin (2*π*x)*sin (2*π*θ)+sin (4*π*x)*cos (2*π*θ))

def angularMultiplier (δ x θ : ℝ) : ℝ := 1+δ*angularSignal θ x

theorem referenceAngleLift_hasDerivAt (δ ν x θ : ℝ) :
    HasDerivAt (referenceAngleLift δ ν x) (angularMultiplier δ x θ) θ := by
  have h : HasDerivAt (fun t : ℝ => 2*π*t) (2*π) θ := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id θ).const_mul (2*π)
  have hd := ((hasDerivAt_id θ).add_const ν).add
    (((h.sin.const_mul (sin (2*π*x))).add (h.cos.const_mul (sin (4*π*x)))).const_mul (δ/(2*π)))
  convert hd using 1
  unfold angularMultiplier angularSignal waveSin frequency
  norm_num only [Int.reduceNeg,Int.cast_one,Int.cast_ofNat,one_mul]
  rw [show 2*(2*π)*x=4*π*x by ring]
  field_simp [pi_ne_zero]
  ring

theorem angularMultiplier_ge {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (x θ : ℝ) :
    3/4 ≤ angularMultiplier δ x θ := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (angularSignal_bound θ x)).1 hδ
  unfold angularMultiplier
  linarith only [h,hδ']

theorem angularMultiplier_continuous (δ : ℝ) :
    Continuous (fun p : ℝ×ℝ => angularMultiplier δ p.1 p.2) := by
  unfold angularMultiplier angularSignal waveSin frequency
  fun_prop

private theorem trig_sin_scale (a x y : ℝ) :
    |sin (a*x)-sin (a*y)| ≤ |a| *|x-y| := by
  simpa only [←mul_sub,abs_mul] using abs_sin_sub_sin_le (a*x) (a*y)

private theorem trig_cos_scale (a x y : ℝ) :
    |cos (a*x)-cos (a*y)| ≤ |a| *|x-y| := by
  simpa only [←mul_sub,abs_mul] using abs_cos_sub_cos_le (a*x) (a*y)

private theorem abs_log_sub_le_of_lower {a b c : ℝ} (hc : 0<c) (ha : c≤a) (hb : c≤b) :
    |log a-log b| ≤ (1/c)*|a-b| := by
  have ha' := hc.trans_le ha
  have hb' := hc.trans_le hb
  have aux {u v : ℝ} (hu : c≤u) (hv : c≤v) (hle : v≤u) :
      log u-log v ≤ (1/c)*(u-v) := by
    have hu' := hc.trans_le hu
    have hv' := hc.trans_le hv
    calc
      log u-log v = log (u/v) := (log_div hu'.ne' hv'.ne').symm
      _ ≤ u/v-1 := log_le_sub_one_of_pos (div_pos hu' hv')
      _ = (u-v)*(1/v) := by field_simp
      _ ≤ (u-v)*(1/c) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hc hv) (sub_nonneg.mpr hle)
      _ = (1/c)*(u-v) := mul_comm _ _
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (log_le_log ha' h))]
    simpa only [neg_sub] using aux hb ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (log_le_log hb' h))]
    exact aux ha hb h

theorem angular_log_phase_variation {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8) (x θ φ : ℝ) :
    |log (angularMultiplier δ x θ)-log (angularMultiplier δ x φ)| ≤ 20*δ*|θ-φ| := by
  have hco := trig_cos_scale (2*π) θ φ
  have hsi := trig_sin_scale (2*π) θ φ
  rw [abs_of_pos (by positivity : 0<2*π)] at hco hsi
  have hs₁ : |waveSin 1 x|≤1 := abs_sin_le_one _
  have hs₂ : |waveSin 2 x|≤1 := abs_sin_le_one _
  have h : |angularSignal θ x-angularSignal φ x| ≤ 4*π*|θ-φ| := by
    unfold angularSignal
    rw [show cos (2*π*θ)*waveSin 1 x-sin (2*π*θ)*waveSin 2 x-
        (cos (2*π*φ)*waveSin 1 x-sin (2*π*φ)*waveSin 2 x)=
        (cos (2*π*θ)-cos (2*π*φ))*waveSin 1 x-
        (sin (2*π*θ)-sin (2*π*φ))*waveSin 2 x by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hc := (mul_le_mul_of_nonneg_left hs₁ (abs_nonneg (cos (2*π*θ)-cos (2*π*φ)))).trans_eq (mul_one _)
    have hs := (mul_le_mul_of_nonneg_left hs₂ (abs_nonneg (sin (2*π*θ)-sin (2*π*φ)))).trans_eq (mul_one _)
    linarith only [hc,hs,hco,hsi]
  have hmult : |angularMultiplier δ x θ-angularMultiplier δ x φ|≤δ*(4*π*|θ-φ|) := by
    unfold angularMultiplier
    rw [show 1+δ*angularSignal θ x-(1+δ*angularSignal φ x)=δ*(angularSignal θ x-angularSignal φ x) by ring,
      abs_mul,abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left h hδ
  exact (abs_log_sub_le_of_lower (by norm_num) (angularMultiplier_ge hδ hδ' x θ)
    (angularMultiplier_ge hδ hδ' x φ)).trans
    ((mul_le_mul_of_nonneg_left hmult (by norm_num)).trans (by
      have hp : (1/(3/4:ℝ))*(4*π) ≤ 20 := by linarith only [Real.pi_lt_d2]
      calc
        (1/(3/4:ℝ))*(δ*(4*π*|θ-φ|)) = ((1/(3/4:ℝ))*(4*π))*(δ*|θ-φ|) := by ring
        _ ≤ 20*(δ*|θ-φ|) := mul_le_mul_of_nonneg_right hp (mul_nonneg hδ (abs_nonneg _))
        _ = _ := by ring))

theorem referenceAngleLift_x_variation {δ : ℝ} (hδ : 0≤δ) (ν x y θ : ℝ) :
    |referenceAngleLift δ ν x θ-referenceAngleLift δ ν y θ| ≤ 3*δ*|x-y| := by
  let a := sin (2*π*x)-sin (2*π*y)
  let b := sin (4*π*x)-sin (4*π*y)
  let s := sin (2*π*θ)
  let c := cos (2*π*θ)
  have ha : |a|≤(2*π)*|x-y| := by simpa [a,abs_of_pos (by positivity : 0<2*π)] using trig_sin_scale (2*π) x y
  have hb : |b|≤(4*π)*|x-y| := by simpa [b,abs_of_pos (by positivity : 0<4*π)] using trig_sin_scale (4*π) x y
  have hsc : |a*s+b*c|≤(6*π)*|x-y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hs : |s|≤1 := abs_sin_le_one _
    have hc : |c|≤1 := abs_cos_le_one _
    have h₁ := (mul_le_mul_of_nonneg_left hs (abs_nonneg a)).trans_eq (mul_one _)
    have h₂ := (mul_le_mul_of_nonneg_left hc (abs_nonneg b)).trans_eq (mul_one _)
    linarith only [ha,hb,h₁,h₂]
  rw [show referenceAngleLift δ ν x θ-referenceAngleLift δ ν y θ=(δ/(2*π))*(a*s+b*c) by
    unfold referenceAngleLift a b s c; ring,abs_mul,abs_of_nonneg (show 0≤δ/(2*π) by positivity)]
  exact (mul_le_mul_of_nonneg_left hsc (by positivity)).trans_eq (by field_simp [pi_ne_zero]; ring)

theorem referenceAngleLift_phase_variation {δ : ℝ} (hδ : 0≤δ) (ν x θ φ : ℝ) :
    |referenceAngleLift δ ν x θ-referenceAngleLift δ ν x φ| ≤ (1+2*δ)*|θ-φ| := by
  let a := sin (2*π*x)
  let b := sin (4*π*x)
  let s := sin (2*π*θ)-sin (2*π*φ)
  let c := cos (2*π*θ)-cos (2*π*φ)
  have hs : |s|≤(2*π)*|θ-φ| := by simpa [s,abs_of_pos (by positivity : 0<2*π)] using trig_sin_scale (2*π) θ φ
  have hc : |c|≤(2*π)*|θ-φ| := by simpa [c,abs_of_pos (by positivity : 0<2*π)] using trig_cos_scale (2*π) θ φ
  have hsc : |a*s+b*c|≤(4*π)*|θ-φ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have ha : |a|≤1 := abs_sin_le_one _
    have hb : |b|≤1 := abs_sin_le_one _
    have h₁ := (mul_le_mul_of_nonneg_right ha (abs_nonneg s)).trans_eq (one_mul _)
    have h₂ := (mul_le_mul_of_nonneg_right hb (abs_nonneg c)).trans_eq (one_mul _)
    linarith only [hs,hc,h₁,h₂]
  rw [show referenceAngleLift δ ν x θ-referenceAngleLift δ ν x φ=θ-φ+(δ/(2*π))*(a*s+b*c) by
    unfold referenceAngleLift a b s c; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0≤δ/(2*π) by positivity)]
  calc
    |θ-φ| + (δ/(2*π))*|a*s+b*c| ≤ |θ-φ| + (δ/(2*π))*((4*π)*|θ-φ|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsc (by positivity))
    _ = (1+2*δ)*|θ-φ| := by field_simp [pi_ne_zero]; ring

theorem angularMultiplier_periodic (δ θ : ℝ) : Periodic (fun x => angularMultiplier δ x θ) 1 := by
  intro x
  have h (j : ℤ) : waveSin j (x+1)=waveSin j x := by
    unfold waveSin frequency
    rw [show (j:ℝ)*(2*π)*(x+1)=(j:ℝ)*(2*π)*x+(j:ℝ)*(2*π) by ring,sin_add_int_mul_two_pi]
  simp only [angularMultiplier,angularSignal,h]

/-- The angular log estimate holds on every full-width tilted
plaque. Its phase is allowed to depend on the horizontal point. -/
theorem tilted_angular_log_mean {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8)
    (θ : ℝ→ℝ) (hθ : Continuous θ) (a : ℝ)
    (hTilt : ∀ x∈Icc a (a+1), |θ x-θ a| ≤ δ/320) :
    (∫ x in a..a+1, log (angularMultiplier δ x (θ x))) ≤ -δ^2/16 := by
  let F (x : ℝ) := log (angularMultiplier δ x (θ x))
  let G (x : ℝ) := log (angularMultiplier δ x (θ a))
  have hF : Continuous F := ((angularMultiplier_continuous δ).comp (continuous_id.prodMk hθ)).log
    (fun x => (lt_of_lt_of_le (by norm_num) (angularMultiplier_ge hδ.le hδ' x (θ x))).ne')
  have hG : Continuous G := ((angularMultiplier_continuous δ).comp (continuous_id.prodMk continuous_const)).log
    (fun x => (lt_of_lt_of_le (by norm_num) (angularMultiplier_ge hδ.le hδ' x (θ a))).ne')
  have hDiff (x : ℝ) (hx : x∈Icc a (a+1)) : F x ≤ G x+δ^2/16 := by
    have h := (angular_log_phase_variation hδ.le hδ' x (θ x) (θ a)).trans
      (mul_le_mul_of_nonneg_left (hTilt x hx) (by positivity : 0≤20*δ))
    have hh := (le_abs_self (F x-G x)).trans h
    linarith only [hh]
  have hP : Periodic G 1 := fun x => congrArg log (angularMultiplier_periodic δ (θ a) x)
  have hInt : (∫ x in a..a+1, G x) ≤ -δ^2/8 := by
    rw [hP.intervalIntegral_add_eq a 0,zero_add]
    exact angular_log_mean hδ hδ' (θ a)
  have h := intervalIntegral.integral_mono_on (μ:=volume) (show a≤a+1 by linarith)
    (hF.intervalIntegrable _ _) ((hG.add continuous_const).intervalIntegrable _ _) hDiff
  change (∫ x in a..a+1, F x) ≤ (∫ x in a..a+1, G x+δ^2/16) at h
  rw [intervalIntegral.integral_add (hG.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,show a+1-a=1 by ring,one_smul] at h
  linarith only [h,hInt]

/-- The angular graph of the n-th lifted image of a horizontal
line, in the actual new horizontal coordinate. -/
def referenceAnglePlaque (k : ℕ) (δ ν φ : ℝ) : ℕ→ℝ→ℝ
  | 0 => fun _ => φ
  | n+1 => fun x =>
    let t := x/(4*(k:ℝ)+1)
    referenceAngleLift δ ν t (referenceAnglePlaque k δ ν φ n t)

theorem referenceAnglePlaque_realized (k n : ℕ) (δ ν ε η μ φ z x : ℝ) :
    let p := (referenceRealLift k δ ν ε η μ)^[n] (x,φ,z)
    p.1=(4*(k:ℝ)+1)^n*x ∧ p.2.1=referenceAnglePlaque k δ ν φ n p.1 := by
  induction n with
  | zero => simp [referenceAnglePlaque]
  | succ n ih =>
    rw [iterate_succ_apply']
    dsimp only
    let p := (referenceRealLift k δ ν ε η μ)^[n] (x,φ,z)
    have hP : (4*(k:ℝ)+1)≠0 := by positivity
    constructor
    · change (4*(k:ℝ)+1)*p.1=(4*(k:ℝ)+1)^(n+1)*x
      rw [ih.1,pow_succ']
      ring
    · change referenceAngleLift δ ν p.1 p.2.1=referenceAngleLift δ ν
          (((4*(k:ℝ)+1)*p.1)/(4*(k:ℝ)+1))
          (referenceAnglePlaque k δ ν φ n (((4*(k:ℝ)+1)*p.1)/(4*(k:ℝ)+1)))
      rw [mul_div_cancel_left₀ _ hP,ih.2]

theorem referenceAnglePlaque_continuous (k n : ℕ) (δ ν φ : ℝ) :
    Continuous (referenceAnglePlaque k δ ν φ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [referenceAnglePlaque,referenceAngleLift]
    fun_prop

theorem referenceAnglePlaque_tilt {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ≤1/8)
    (ν φ : ℝ) (n : ℕ) (x y : ℝ) :
    |referenceAnglePlaque k δ ν φ n x-referenceAnglePlaque k δ ν φ n y| ≤
      (4*δ/(4*(k:ℝ)-1))*|x-y| := by
  let m : ℝ := 4*(k:ℝ)+1
  have hk' : (2:ℝ)≤k := by exact_mod_cast hk
  have hm : 2 < m := by dsimp [m]; linarith
  let C := 4*δ/(m-2)
  have hC : 0≤C := div_nonneg (by positivity) (by linarith)
  rw [show 4*(k:ℝ)-1=m-2 by dsimp [m]; ring]
  change _ ≤ C*|x-y|
  revert x y
  induction n with
  | zero =>
    intro x y
    simp only [referenceAnglePlaque,sub_self,abs_zero]
    positivity
  | succ n ih =>
    intro x y
    let F := referenceAnglePlaque k δ ν φ n
    let X := x/m
    let Y := y/m
    let A := referenceAngleLift δ ν
    change |A X (F X)-A Y (F Y)|≤C*|x-y|
    have hsplit : |A X (F X)-A Y (F Y)| ≤ |A X (F X)-A Y (F X)|+|A Y (F X)-A Y (F Y)| := abs_sub_le _ _ _
    have h₂ := (referenceAngleLift_phase_variation hδ ν Y (F X) (F Y)).trans
      (mul_le_mul_of_nonneg_left (ih X Y) (by positivity : 0≤1+2*δ))
    have h := hsplit.trans (add_le_add (referenceAngleLift_x_variation hδ ν X Y (F X)) h₂)
    have hCoeff : 3*δ+(1+2*δ)*C ≤ m*C := by
      have hA : (m-2)*C=4*δ := by dsimp only [C]; field_simp [show m-2≠0 by linarith]
      have hB := mul_le_mul_of_nonneg_right (show 1+2*δ≤2 by linarith) hC
      nlinarith only [hA,hB,hδ]
    have h' : |X-Y|=|x-y|/m := by dsimp [X,Y]; rw [←sub_div,abs_div,abs_of_pos (show 0 < m by linarith)]
    refine h.trans ?_
    calc
      3*δ*|X-Y|+(1+2*δ)*(C*|X-Y|) = (3*δ+(1+2*δ)*C)*(|x-y|/m) := by rw [←h']; ring
      _ ≤ (m*C)*(|x-y|/m) := mul_le_mul_of_nonneg_right hCoeff (div_nonneg (abs_nonneg _) (by linarith))
      _ = C*|x-y| := by field_simp [show m ≠ 0 by linarith]

/-- At sufficiently large degree, the uniform negative angular
bound holds on every unit interval of every actual forward plaque. -/
theorem referenceAnglePlaque_log_mean {k : ℕ} (hk : 321≤k) {δ : ℝ} (hδ : 0<δ)
    (hδ' : δ≤1/8) (ν φ : ℝ) (n : ℕ) (a : ℝ) :
    (∫ x in a..a+1, log (angularMultiplier δ x (referenceAnglePlaque k δ ν φ n x))) ≤ -δ^2/16 := by
  have hk' : (321:ℝ)≤k := by exact_mod_cast hk
  have hK : 2≤k := by omega
  have hC : 4*δ/(4*(k:ℝ)-1) ≤ δ/320 := by
    apply (div_le_iff₀ (by linarith : 0<4*(k:ℝ)-1)).2
    have h := mul_le_mul_of_nonneg_left (show (1280:ℝ)≤4*(k:ℝ)-1 by linarith) (show 0≤δ/320 by positivity)
    linarith only [h]
  apply tilted_angular_log_mean hδ hδ' _ (referenceAnglePlaque_continuous k n δ ν φ) a
  intro x hx
  have h' : |x-a|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith only [hx.2]
  refine (referenceAnglePlaque_tilt hK hδ.le hδ' ν φ n x a).trans ?_
  simpa only [mul_one] using mul_le_mul hC h' (abs_nonneg _) (show 0≤δ/320 by positivity)

#print axioms referenceAngleLift_hasDerivAt
#print axioms tilted_angular_log_mean
#print axioms referenceAnglePlaque_realized
#print axioms referenceAnglePlaque_tilt
#print axioms referenceAnglePlaque_log_mean

end
end BasinCrisis
