import NT.RandomGraphs.Analyticity.LeafDerivatives

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

def rcc (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  rc b p * (2-hazard₂ (leafRoot b p)*rc b p) / slope b p

def rcu (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (ru b p + b - hazard₂ (leafRoot b p)*rc b p*ru b p) / slope b p

def ruu (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(hazard₂ (leafRoot b p)*(ru b p)^2) / slope b p

theorem slope_hasFDerivAt {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    HasFDerivAt (slope b)
      (hazard₂ (leafRoot b p) • row (rc b p) (ru b p) - ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have h := ((hazard₁_deriv ((leaf_spec hb hb' hp).1.2.trans (by norm_num))).comp_hasFDerivAt p
    (leaf_hasFDerivAt hb hb' hp)).sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  exact h

theorem real_div_hasFDerivAt {f g : ℝ × ℝ → ℝ} {F G : Row} {p : ℝ × ℝ}
    (hf : HasFDerivAt f F p) (hg : HasFDerivAt g G p) (h : g p ≠ 0) :
    HasFDerivAt (fun q => f q/g q) ((g p)⁻¹ • F - (f p/(g p)^2) • G) p := by
  have hD := hf.mul ((hasDerivAt_inv h).comp_hasFDerivAt p hg)
  have he : (g p)⁻¹ • F - (f p/(g p)^2) • G =
      f p • (-(g p ^ 2)⁻¹ • G) + (g p)⁻¹ • F := by
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he]
  simpa only [div_eq_mul_inv,Pi.mul_apply,Function.comp_apply] using hD

theorem rc_hasFDerivAt {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    HasFDerivAt (rc b) (row (rcc b p) (rcu b p)) p := by
  have hne : slope b p ≠ 0 := (leaf_slope hb hb' hp).1.ne'
  have hN := (leaf_hasFDerivAt hb hb' hp).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p).const_mul b)
  have h := real_div_hasFDerivAt hN (slope_hasFDerivAt hb hb' hp) hne
  have he : leafRoot b p + b*p.2 = rc b p * slope b p :=
    by unfold rc; field_simp [hne]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [row_apply,ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, rcc, rcu]
  change _ = (slope b p)⁻¹ * (rc b p*v.1+ru b p*v.2+b*v.2) -
      ((leafRoot b p+b*p.2)/(slope b p)^2) *
        (hazard₂ (leafRoot b p)*(rc b p*v.1+ru b p*v.2)-v.1)
  rw [he]
  field_simp [hne]
  ring

theorem ru_hasFDerivAt {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    HasFDerivAt (ru b) (row (rcu b p) (ruu b p)) p := by
  have hne : slope b p ≠ 0 := (leaf_slope hb hb' hp).1.ne'
  have hN := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p).mul_const b
  have h := real_div_hasFDerivAt hN (slope_hasFDerivAt hb hb' hp) hne
  have he : p.1*b = ru b p * slope b p := by unfold ru; field_simp [hne]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [row_apply,ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, rcu, ruu]
  change _ = (slope b p)⁻¹ * (b*v.1) - (p.1*b/(slope b p)^2) *
      (hazard₂ (leafRoot b p)*(rc b p*v.1+ru b p*v.2)-v.1)
  rw [he]
  field_simp [hne]
  ring

theorem hazard_upper {r : ℝ} (hr : r<1) : hazard r ≤ r/(1-r) := by
  have hp : 0<1-r := sub_pos.mpr hr
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : (1-r)⁻¹-1 = r/(1-r) := by field_simp [hp.ne']; ring
  simpa only [hazard, he] using h

theorem rcc_at_one_lower {b : ℝ} (hb : 0<b) (hb' : b≤1/256)
    {u : ℝ} (hu : u∈Ioo (9/10:ℝ) 1) :
    1/(8*Real.sqrt b) ≤ rcc b (1,u) := by
  have hp : ((1:ℝ),u) ∈ domain := ⟨by norm_num,hu⟩
  obtain ⟨hr,he⟩ := leaf_spec hb hb' hp
  let r := leafRoot b (1,u)
  have hR : r∈Ioo (0:ℝ) (1/2) := hr
  have hr1 : r<1 := hR.2.trans (by norm_num)
  have hrpos : 0<r := hR.1
  have hu1 : u<1 := hu.2
  have hGap : hazard r-r = b*u := by
    change hazard r-1*r-1*b*u=0 at he
    linarith only [he]
  have hbound : r^2 ≤ 2*b := by
    have h := mul_le_of_le_one_right hb.le hu1.le
    linarith only [hazard_gap_ge hrpos.le hr1,hGap,h]
  have hsmall : r < 1/10 := by
    by_contra! h
    nlinarith only [hbound,hb',mul_nonneg (sub_nonneg.mpr h) (show 0≤r+1/10 by linarith)]
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hrr : r≤2*Real.sqrt b := by
    apply (sq_le_sq₀ hrpos.le (by positivity)).mp
    nlinarith only [hbound,Real.sq_sqrt hb.le,hb]
  have hd : slope b (1,u) = r/(1-r) := by
    change (1-r)⁻¹-1 = r/(1-r)
    field_simp [show 1-r≠0 by linarith]
    ring
  have hdpos : 0 < slope b (1,u) := (leaf_slope hb hb' hp).1
  have hdBound : slope b (1,u) ≤ 4*Real.sqrt b := by
    rw [hd,div_le_iff₀ (sub_pos.mpr hr1)]
    nlinarith only [hrr,mul_nonneg hs.le (show 0≤1/2-r by linarith [hR.2])]
  have hrc : rc b (1,u) = hazard r / (r/(1-r)) := by
    unfold rc
    rw [hd]
    change (r+b*u)/(r/(1-r)) = _
    congr 1
    linarith only [hGap]
  have hrcLower : 1-r≤rc b (1,u) := by
    rw [hrc, le_div_iff₀ (div_pos hrpos (sub_pos.mpr hr1))]
    calc
      _ = r := by field_simp [show 1-r≠0 by linarith]
      _ ≤ hazard r := hazard_ge hrpos.le hr1
  have hrcUpper : rc b (1,u) ≤ 1 := by
    rw [hrc, div_le_iff₀ (div_pos hrpos (sub_pos.mpr hr1)), one_mul]
    exact hazard_upper hr1
  have hH : hazard₂ r ≤ 5/4 := by
    have hI : (1-r)⁻¹ ≤ (9/10:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hsmall])
    have hS := pow_le_pow_left₀ (inv_nonneg.2 (sub_pos.mpr hr1).le) hI 2
    exact hS.trans (by norm_num)
  have hH0 : 0 ≤ hazard₂ r := sq_nonneg _
  have hprod : hazard₂ r * rc b (1,u) ≤ 5/4 :=
    (mul_le_of_le_one_right hH0 hrcUpper).trans hH
  have hnum : 1/2 ≤ rc b (1,u) * (2-hazard₂ r*rc b (1,u)) := by
    have h := mul_le_mul (show (9/10:ℝ)≤rc b (1,u) by linarith)
      (show (3/4:ℝ)≤2-hazard₂ r*rc b (1,u) by linarith)
      (by norm_num) (by linarith)
    linarith only [h]
  unfold rcc
  change 1/(8*Real.sqrt b) ≤ rc b (1,u)*(2-hazard₂ r*rc b (1,u))/slope b (1,u)
  rw [div_le_div_iff₀ (by positivity) hdpos]
  calc
    _ ≤ 4*Real.sqrt b := by simpa using hdBound
    _ = (1/2)*(8*Real.sqrt b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)

#print axioms rc_hasFDerivAt
#print axioms ru_hasFDerivAt
#print axioms rcc_at_one_lower
end
end BJR
