import NT.NetworkScience.IsolatedCenter.Mesh
import NT.NetworkScience.IsolatedCenter.Potential

namespace Flock

open ComplexConjugate

noncomputable section

def unit (x : ℂ) : ℂ := x / (‖x‖:ℂ)

theorem unit_norm {x : ℂ} (hx : 0 < ‖x‖) : ‖unit x‖=1 := by
  unfold unit
  rw [norm_div,Complex.norm_of_nonneg (norm_nonneg x),div_self hx.ne']

@[simp] theorem unit_neg (x : ℂ) : unit (-x) = -unit x := by
  simp [unit,neg_div]

theorem unit_error {x : ℂ} (hx : 0 < ‖x‖) : ‖unit x-x‖=|‖x‖-1| := by
  have hn : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : unit x-x = (↑(1/‖x‖-1):ℂ)*x := by
    simp only [unit,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one]
    field_simp
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh : (1/‖x‖-1)*‖x‖ = -(‖x‖-1) := by field_simp; ring
  calc
    _ = |(1/‖x‖-1)*‖x‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg x)]
    _ = _ := by rw [hh,abs_neg]

def turn (a b : ℂ) : ℂ := conj a * b

theorem turn_norm {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) : ‖turn a b‖=1 := by
  rw [turn,norm_mul,Complex.norm_conj,ha,hb,one_mul]

theorem turn_apply {a : ℂ} (b : ℂ) (ha : ‖a‖=1) : a*turn a b=b := by
  rw [turn,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha,one_pow,Complex.ofReal_one,one_mul]

theorem turn_rot {r : ℂ} (hr : ‖r‖=1) (a b : ℂ) : turn (r*a) (r*b)=turn a b := by
  have hh : r * conj r = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hr,one_pow,Complex.ofReal_one]
  rw [turn,map_mul]
  calc
    _ = (r*conj r)*(conj a*b) := by ring
    _ = _ := by rw [hh,one_mul]; rfl

theorem unit_product_gap {a b c d : ℂ} (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ‖a*b-c*d‖≤‖a-c‖+‖b-d‖ := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  exact (norm_add_le _ _).trans (by simp only [norm_mul,hb,hc,mul_one,one_mul,le_refl])

theorem turn_gap {a b c d : ℂ} (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ‖turn a b-turn c d‖≤‖a-c‖+‖b-d‖ := by
  unfold turn
  simpa only [←map_sub,Complex.norm_conj] using
    (unit_product_gap (a:=conj a) (c:=conj c) hb (by rw [Complex.norm_conj,hc]) :
      ‖conj a*b-conj c*d‖ ≤ ‖conj a-conj c‖+‖b-d‖)

theorem norm_sub_sub_bound (a b c d : ℂ) : ‖(a-b)-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show (a-b)-(c-d)=(a-c)+ -(b-d) by ring]
  simpa only [norm_neg] using norm_add_le (a-c) (-(b-d))

theorem norm_sub_tri (a b c : ℂ) : ‖a-c‖≤‖a-b‖+‖b-c‖ := by
  rw [show a-c=(a-b)+(b-c) by ring]
  exact norm_add_le _ _

private theorem re_turn {a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ‖a-b‖^2=2-2*(turn a b).re := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq a,Complex.normSq_eq_norm_sq b,ha,hb]
  unfold turn
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem norm_coordinates (a : ℂ) : a.re^2+a.im^2=‖a‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

/-- The crude proximity condition selects the same oriented half circle.
Once that sign is fixed, the real-coordinate error bounds the imaginary error. -/
theorem unit_turn_control {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hwre : w.re=1/2)
    (hnear : ‖z-w‖ ≤ 1/100) (hre : |z.re-w.re| ≤ 5*eta) :
    ‖z-w‖ ≤ 10*eta := by
  have hzi := norm_coordinates z
  have hwi := norm_coordinates w
  rw [hz,one_pow] at hzi
  rw [hw,one_pow,hwre] at hwi
  have hwim : (4:ℝ)/5 ≤ |w.im| := by
    apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    nlinarith
  have hdiff : |z.im-w.im| ≤ 1/100 := by
    exact (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-w) :
      |z.im-w.im| ≤ ‖z-w‖).trans hnear
  have hsum : (3:ℝ)/2 ≤ |z.im+w.im| := by
    have hb := abs_le.mp hdiff
    by_cases hp : 0 ≤ w.im
    · rw [abs_of_nonneg hp] at hwim
      have hs : 0 ≤ z.im+w.im := by linarith
      rw [abs_of_nonneg hs]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge hp)] at hwim
      have hs : z.im+w.im ≤ 0 := by linarith
      rw [abs_of_nonpos hs]
      linarith
  have hsum' : |z.re+w.re| ≤ (3:ℝ)/2 := by
    rw [hwre] at hre ⊢
    have h := abs_le.mp hre
    norm_num [eta,delta] at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : (z.im-w.im)*(z.im+w.im) = -((z.re-w.re)*(z.re+w.re)) := by
    nlinarith only [hzi,hwi,hwre,congrArg (fun t : ℝ=>t^2) hwre]
  have habs := congrArg abs he
  rw [abs_mul,abs_neg,abs_mul] at habs
  have hle : |z.im-w.im| ≤ |z.re-w.re| := by
    have h₁ := mul_le_mul_of_nonneg_left hsum (abs_nonneg (z.im-w.im))
    have h₂ := mul_le_mul_of_nonneg_left hsum' (abs_nonneg (z.re-w.re))
    linarith only [h₁,h₂,habs]
  have hn := Complex.norm_le_abs_re_add_abs_im (z-w)
  rw [Complex.sub_im,Complex.sub_re] at hn
  linarith only [hn,hre,hle]

/-- A common endpoint with three almost-unit sides transfers the direction
estimate across one lattice triangle. The reference tube prevents flips. -/
theorem triangle_transfer {r a b x y : ℂ} (hr : ‖r‖=1)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hab : ‖a-b‖=1)
    (hx : |‖x‖-1| ≤ eta) (hy : |‖y‖-1| ≤ eta)
    (hxy : |‖x-y‖-1| ≤ eta) (hX : ‖x-r*a‖ ≤ 2*delta) (hY : ‖y-r*b‖ ≤ 2*delta)
    {k : ℂ} (hk : ‖k‖=1) : ‖unit y-k*b‖ ≤ ‖unit x-k*a‖+10*eta := by
  have hx₀ : 0 < ‖x‖ := by have h := (abs_le.mp hx).1; norm_num [eta,delta] at h; linarith
  have hy₀ : 0 < ‖y‖ := by have h := (abs_le.mp hy).1; norm_num [eta,delta] at h; linarith
  let u := unit x
  let v := unit y
  have hu : ‖u‖=1 := unit_norm hx₀
  have hv : ‖v‖=1 := unit_norm hy₀
  have hux : ‖u-x‖≤eta := (unit_error hx₀).trans_le hx
  have hvy : ‖v-y‖≤eta := (unit_error hy₀).trans_le hy
  have hΔ : |‖u-v‖-‖x-y‖| ≤ 2*eta :=
    (abs_norm_sub_norm_le _ _).trans ((norm_sub_sub_bound _ _ _ _).trans (by linarith))
  have h₁ : |‖u-v‖-1| ≤ 3*eta := by
    rw [show ‖u-v‖-1=(‖u-v‖-‖x-y‖)+(‖x-y‖-1) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have h₂ : ‖u-v‖+1 ≤ 3 := by
    have h := (abs_le.mp h₁).2
    norm_num [eta,delta] at h
    linarith
  have h₃ : |‖u-v‖^2-1| ≤ 9*eta := by
    rw [show ‖u-v‖^2-1=(‖u-v‖-1)*(‖u-v‖+1) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖u-v‖+1)]
    have h := mul_le_mul h₁ h₂ (by positivity) (show 0 ≤ 3*eta by positivity [eta_pos])
    linarith
  have hwa : (turn a b).re=1/2 := by
    have he := re_turn ha hb
    rw [hab,one_pow] at he
    linarith
  have hre : |(turn u v).re-(turn a b).re| ≤ 5*eta := by
    rw [re_turn hu hv,show 2-2*(turn u v).re-1=(-2)*((turn u v).re-(turn a b).re) by linarith] at h₃
    rw [abs_mul] at h₃
    norm_num at h₃
    linarith [eta_pos]
  have hra : ‖r*a‖=1 := by simp [hr,ha]
  have hne : ‖turn u v-turn a b‖ ≤ 1/100 := by
    rw [←turn_rot hr a b]
    refine (turn_gap hv hra).trans ?_
    have hx' := norm_sub_tri u x (r*a)
    have hy' := norm_sub_tri v y (r*b)
    norm_num [delta,eta] at hux hvy hX hY
    linarith
  have hturn := unit_turn_control (turn_norm hu hv) (turn_norm ha hb) hwa hne hre
  have hka : ‖k*a‖=1 := by simp [hk,ha]
  have he : k*b=(k*a)*turn a b := by rw [mul_assoc,turn_apply b ha]
  calc
    ‖unit y-k*b‖ = ‖u*turn u v-(k*a)*turn a b‖ := by rw [turn_apply v hu,←he]
    _ ≤ ‖u-k*a‖+‖turn u v-turn a b‖ := unit_product_gap (turn_norm hu hv) hka
    _ ≤ _ := add_le_add le_rfl hturn

#print axioms triangle_transfer
end
end Flock
