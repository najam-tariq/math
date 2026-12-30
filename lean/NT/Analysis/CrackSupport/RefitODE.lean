import NT.Analysis.CrackSupport.InsertCut

open Set MeasureTheory Real
open scoped Interval

namespace MumfordShah
noncomputable section

private def expMode (q a : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (q*(x-a)) * ∫ t in a..x, exp (-q*(t-a)) * G t

private theorem expMode_hasDerivAt (q a x : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    HasDerivAt (expMode q a G) (q * expMode q a G x + G x) x := by
  let k (t : ℝ) := exp (-q*(t-a)) * G t
  have hk : Continuous k := by dsimp only [k]; fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable a x)
    hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have he := (((hasDerivAt_id x).sub_const a).const_mul q).exp
  have hh := he.mul hi
  convert hh using 1
  simp only [expMode, k, id_eq, mul_one]
  have hprod : exp (q*(x-a))*exp (-q*(x-a)) = 1 := by
    rw [← exp_add, show q*(x-a) + -q*(x-a) = 0 by ring, exp_zero]
  rw [← mul_assoc (exp (q*(x-a))) (exp (-q*(x-a))) (G x),hprod,one_mul]
  ring

private theorem expMode_zero (q a : ℝ) (G : ℝ → ℝ) : expMode q a G a = 0 := by
  simp [expMode]

/-- A particular solution of the inhomogeneous fit equation, with both
initial value and initial slope zero at the chosen origin. -/
def forcedPiece (μ a : ℝ) (G : ℝ → ℝ) (hG : Continuous G) : Piece where
  f x := -(μ/2) * (expMode μ a G x - expMode (-μ) a G x)
  d x := -(μ^2/2) * (expMode μ a G x + expMode (-μ) a G x)
  derivative x := by
    have h := ((expMode_hasDerivAt μ a x hG).sub (expMode_hasDerivAt (-μ) a x hG)).const_mul (-(μ/2))
    convert h using 1
    ring
  continuous_d := by
    have h (q : ℝ) : Continuous (expMode q a G) := continuous_iff_continuousAt.mpr fun x =>
      (expMode_hasDerivAt q a x hG).continuousAt
    exact continuous_const.mul ((h μ).add (h (-μ)))

@[simp] theorem forcedPiece_value_zero (μ a : ℝ) (G : ℝ → ℝ) (hG : Continuous G) :
    (forcedPiece μ a G hG).f a = 0 := by simp [forcedPiece,expMode_zero]

@[simp] theorem forcedPiece_slope_zero (μ a : ℝ) (G : ℝ → ℝ) (hG : Continuous G) :
    (forcedPiece μ a G hG).d a = 0 := by simp [forcedPiece,expMode_zero]

theorem forcedPiece_second_derivative (μ a x : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    HasDerivAt (forcedPiece μ a G hG).d (μ^2*((forcedPiece μ a G hG).f x - G x)) x := by
  have h := ((expMode_hasDerivAt μ a x hG).add (expMode_hasDerivAt (-μ) a x hG)).const_mul (-(μ^2/2))
  convert h using 1
  simp only [forcedPiece]
  ring

/-- The fitted solution on one positive-length cut interval with free
endpoints. This is a real construction, not an existence premise. -/
def neumannRefit (μ a b : ℝ) (G : ℝ → ℝ) (hG : Continuous G) : Piece :=
  let u := forcedPiece μ a G hG
  u.add (coshPiece (-u.d b/(μ*sinh (μ*(b-a)))) μ a)

theorem neumannRefit_fitted (μ a b : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    Fitted μ G (neumannRefit μ a b G hG) a b := by
  apply correction_fitted
  · exact fun x _ => forcedPiece_second_derivative μ a x hG
  · exact fun x _ => coshPiece_homogeneous _ _ _ x

theorem neumannRefit_endpoints {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) {G : ℝ → ℝ} (hG : Continuous G) :
    (neumannRefit μ a b G hG).d a = 0 ∧ (neumannRefit μ a b G hG).d b = 0 := by
  constructor
  · simp [neumannRefit,Piece.add,coshPiece]
  · let u := forcedPiece μ a G hG
    have h : μ*sinh (μ*(b-a)) ≠ 0 :=
      (mul_pos hμ (sinh_pos_iff.mpr (mul_pos hμ (sub_pos.mpr hab)))).ne'
    change u.d b + (-u.d b/(μ*sinh (μ*(b-a))))*μ*sinh (μ*(b-a)) = 0
    rw [mul_assoc,div_mul_cancel₀ _ h,add_neg_cancel]

private theorem half_span_endpoints (a b μ : ℝ) :
    μ*(a-(a+b)/2) = -(μ*(b-a)/2) ∧ μ*(b-(a+b)/2) = μ*(b-a)/2 := by
  constructor <;> ring

/-- The uncut circle solution on its fundamental interval. Its additive
seam twist can be any real number, including the datum's actual twist. -/
def twistedRefit (μ a b Δ : ℝ) (G : ℝ → ℝ) (hG : Continuous G) : Piece :=
  let u := forcedPiece μ a G hG
  let o := (a+b)/2
  let L := μ*(b-a)/2
  let A := (u.d a-u.d b)/(2*μ*sinh L)
  let B := (Δ-(u.f b-u.f a))/(2*sinh L)
  (u.add (coshPiece A μ o)).add (sinhPiece B μ o)

theorem twistedRefit_second_derivative (μ a b Δ x : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    let u := twistedRefit μ a b Δ G hG
    HasDerivAt u.d (μ^2*(u.f x-G x)) x := by
  let u := twistedRefit μ a b Δ G hG
  have h : Fitted μ G u x x := by
    apply correction_fitted
    · apply correction_fitted
      · exact fun t _ => forcedPiece_second_derivative μ a t hG
      · exact fun t _ => coshPiece_homogeneous _ _ _ t
    · exact fun t _ => sinhPiece_homogeneous _ _ _ t
  exact h x (by simp)

theorem twistedRefit_fitted (μ a b Δ : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    Fitted μ G (twistedRefit μ a b Δ G hG) a b :=
  fun x _ => twistedRefit_second_derivative μ a b Δ x hG

theorem twistedRefit_endpoints {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) (Δ : ℝ)
    {G : ℝ → ℝ} (hG : Continuous G) :
    (twistedRefit μ a b Δ G hG).f b - (twistedRefit μ a b Δ G hG).f a = Δ ∧
    (twistedRefit μ a b Δ G hG).d b = (twistedRefit μ a b Δ G hG).d a := by
  let u := forcedPiece μ a G hG
  let L := μ*(b-a)/2
  have hL : 0<L := div_pos (mul_pos hμ (sub_pos.mpr hab)) (by norm_num)
  have hS : 0<sinh L := sinh_pos_iff.mpr hL
  have hfn : 2*sinh L ≠ 0 := (mul_pos (by norm_num) hS).ne'
  have hdn : 2*μ*sinh L ≠ 0 := (mul_pos (mul_pos (by norm_num) hμ) hS).ne'
  have ha := (half_span_endpoints a b μ).1
  have hb := (half_span_endpoints a b μ).2
  constructor
  · simp only [twistedRefit,Piece.add,coshPiece,sinhPiece,ha,hb,cosh_neg,sinh_neg]
    let A : ℝ := (u.d a-u.d b)/(2*μ*sinh L)
    let B : ℝ := (Δ-(u.f b-u.f a))/(2*sinh L)
    change (u.f b+A*cosh L+B*sinh L)-(u.f a+A*cosh L+B*(-sinh L)) = Δ
    have he : B*(2*sinh L) = Δ-(u.f b-u.f a) := div_mul_cancel₀ _ hfn
    linarith only [he, show 2*(B*sinh L)=B*(2*sinh L) by ring]
  · simp only [twistedRefit,Piece.add,coshPiece,sinhPiece,ha,hb,cosh_neg,sinh_neg]
    let A : ℝ := (u.d a-u.d b)/(2*μ*sinh L)
    let B : ℝ := (Δ-(u.f b-u.f a))/(2*sinh L)
    change u.d b+A*μ*sinh L+B*μ*cosh L = u.d a+A*μ*(-sinh L)+B*μ*cosh L
    have he : A*(2*μ*sinh L) = u.d a-u.d b := div_mul_cancel₀ _ hdn
    linarith only [he, show 2*(A*μ*sinh L)=A*(2*μ*sinh L) by ring,
      show A*μ*(-sinh L)=-(A*μ*sinh L) by ring]

private theorem expMode_joint_continuous (q : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ => expMode q p.1 G p.2) := by
  let k (t : ℝ) := exp (-q*t)*G t
  let H (x : ℝ) := ∫ t in (0:ℝ)..x, k t
  have hk : Continuous k := by dsimp only [k]; fun_prop
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 x)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).continuousAt
  have hsub (a x : ℝ) : ∫ t in a..x, k t = H x - H a := by
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hk.intervalIntegrable 0 a) (hk.intervalIntegrable a x)
    dsimp [H]
    linarith only [he]
  have he (a x : ℝ) : expMode q a G x = exp (q*x)*(H x-H a) := by
    have hk' : (fun t => exp (-q*(t-a))*G t) = fun t => exp (q*a)*k t := by
      funext t
      dsimp only [k]
      rw [←mul_assoc, ←exp_add, show q*a + -q*t = -q*(t-a) by ring]
    rw [expMode,hk',intervalIntegral.integral_const_mul,←mul_assoc,←exp_add,
      show q*(x-a)+q*a=q*x by ring,hsub]
  simp_rw [he]
  exact (continuous_exp.comp (continuous_const.mul continuous_snd)).mul
    ((hH.comp continuous_snd).sub (hH.comp continuous_fst))

theorem forcedPiece_value_joint_continuous (μ : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ => (forcedPiece μ p.1 G hG).f p.2) :=
  continuous_const.mul ((expMode_joint_continuous μ hG).sub (expMode_joint_continuous (-μ) hG))

theorem forcedPiece_slope_joint_continuous (μ : ℝ) {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (fun p : ℝ × ℝ => (forcedPiece μ p.1 G hG).d p.2) :=
  continuous_const.mul ((expMode_joint_continuous μ hG).add (expMode_joint_continuous (-μ) hG))

/-- The domain where both endpoints of a Neumann segment are ordered and
distinct. The collision extension for the optimized cost is separate. -/
def refitOrdered : Set (ℝ × ℝ) := {p | p.1<p.2}

theorem refitOrdered_open : IsOpen refitOrdered := isOpen_lt continuous_fst continuous_snd

private theorem neumannCoefficient_continuousOn {μ : ℝ} (hμ : 0<μ) {G : ℝ → ℝ} (hG : Continuous G) :
    ContinuousOn (fun ab : ℝ × ℝ =>
      -(forcedPiece μ ab.1 G hG).d ab.2 / (μ*sinh (μ*(ab.2-ab.1)))) refitOrdered := by
  have h : Continuous (fun ab : ℝ × ℝ => μ*sinh (μ*(ab.2-ab.1))) :=
    continuous_const.mul (continuous_sinh.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))
  exact (forcedPiece_slope_joint_continuous μ hG).neg.continuousOn.div h.continuousOn
    (fun ab hab => (mul_pos hμ (sinh_pos_iff.mpr (mul_pos hμ (sub_pos.mpr hab)))).ne')

/-- Joint continuity of the actual Neumann fit in its endpoints and the
evaluation point, away from diagonal endpoint collisions. -/
theorem neumannRefit_value_continuousOn {μ : ℝ} (hμ : 0<μ) {G : ℝ → ℝ} (hG : Continuous G) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (neumannRefit μ p.1.1 p.1.2 G hG).f p.2)
      (refitOrdered ×ˢ (univ : Set ℝ)) := by
  unfold neumannRefit Piece.add coshPiece
  have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) := continuous_fst.fst.prodMk continuous_snd
  have h := (forcedPiece_value_joint_continuous μ hG).comp hp
  have hd : Continuous (fun p : (ℝ × ℝ) × ℝ => μ*(p.2-p.1.1)) :=
    continuous_const.mul (continuous_snd.sub continuous_fst.fst)
  exact h.continuousOn.add (((neumannCoefficient_continuousOn hμ hG).comp continuous_fst.continuousOn
    (fun _ hx => hx.1)).mul (continuous_cosh.comp hd).continuousOn)

theorem neumannRefit_slope_continuousOn {μ : ℝ} (hμ : 0<μ) {G : ℝ → ℝ} (hG : Continuous G) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (neumannRefit μ p.1.1 p.1.2 G hG).d p.2)
      (refitOrdered ×ˢ (univ : Set ℝ)) := by
  unfold neumannRefit Piece.add coshPiece
  have hp : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) := continuous_fst.fst.prodMk continuous_snd
  have h := (forcedPiece_slope_joint_continuous μ hG).comp hp
  have hd : Continuous (fun p : (ℝ × ℝ) × ℝ => μ*(p.2-p.1.1)) :=
    continuous_const.mul (continuous_snd.sub continuous_fst.fst)
  exact h.continuousOn.add ((((neumannCoefficient_continuousOn hμ hG).comp continuous_fst.continuousOn
    (fun _ hx => hx.1)).mul continuousOn_const).mul (continuous_sinh.comp hd).continuousOn)

#print axioms neumannRefit_fitted
#print axioms neumannRefit_endpoints
#print axioms twistedRefit_fitted
#print axioms twistedRefit_endpoints
#print axioms neumannRefit_value_continuousOn
#print axioms neumannRefit_slope_continuousOn

end
end MumfordShah
