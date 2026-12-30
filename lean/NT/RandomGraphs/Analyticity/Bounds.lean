import NT.RandomGraphs.Analyticity.Curvature

namespace BJR
open Set
noncomputable section

theorem leaf_first_bounds {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    0≤rc b p ∧ rc b p≤6 ∧ 0≤ru b p ∧ ru b p≤3*Real.sqrt b := by
  obtain ⟨hr,he⟩ := leaf_spec hb hb' hp
  obtain ⟨hd,hrd,_⟩ := leaf_slope hb hb' hp
  have hs := leaf_slope_sqrt hb hb' hp
  have hc : 0<p.1 := (by have := hp.1.1; linarith)
  have hu : 0<p.2 := (by have := hp.2.1; linarith)
  have hbs := Real.sq_sqrt hb.le
  have hsn := Real.sqrt_nonneg b
  have hrc0 : 0 ≤ rc b p :=
    div_nonneg (add_nonneg hr.1.le (mul_nonneg hb.le hu.le)) hd.le
  have hru0 : 0 ≤ ru b p := div_nonneg (mul_nonneg hc.le hb.le) hd.le
  refine ⟨hrc0,?_,hru0,?_⟩
  · have hh := hazard_upper (hr.2.trans (by norm_num))
    have hx : hazard (leafRoot b p) = p.1*(leafRoot b p+b*p.2) := by
      change hazard (leafRoot b p)-p.1*leafRoot b p-p.1*b*p.2=0 at he
      linarith only [he]
    have hX : leafRoot b p / (1-leafRoot b p) ≤ 2*leafRoot b p := by
      rw [div_le_iff₀ (by linarith [hr.2])]
      nlinarith only [mul_nonneg hr.1.le (show 0≤1-2*leafRoot b p by linarith [hr.2])]
    unfold rc
    rw [div_le_iff₀ hd]
    have h3 := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤p.1 from hp.1.1.le)
      (show 0≤leafRoot b p+b*p.2 from add_nonneg hr.1.le (mul_nonneg hb.le hu.le))
    rw [←hx] at h3
    nlinarith only [h3,hh,hX,hrd,hd]
  · unfold ru
    rw [div_le_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_right hp.1.2.le hb.le
    have h2 := mul_le_mul_of_nonneg_left hs hsn
    nlinarith only [h1,h2,hbs,hb]

theorem hazard₂_bounds {r : ℝ} (hr : r∈Ioo (0:ℝ) (1/2)) :
    0≤hazard₂ r ∧ hazard₂ r≤4 := by
  refine ⟨sq_nonneg _,?_⟩
  have hi : (1-r)⁻¹ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hr.2])
  have h := pow_le_pow_left₀ (inv_nonneg.2 (show 0≤1-r by linarith [hr.2])) hi 2
  exact h.trans (by norm_num)

theorem leaf_second_bounds {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ}
    (hp : p∈domain) :
    |rcc b p|≤312/Real.sqrt b ∧ |rcu b p|≤152 ∧ |ruu b p|≤72*Real.sqrt b := by
  obtain ⟨hC0,hC,hU0,hU⟩ := leaf_first_bounds hb hb' hp
  obtain ⟨hh0,hh⟩ := hazard₂_bounds (leaf_spec hb hb' hp).1
  have hd := (leaf_slope hb hb' hp).1
  have hsd := leaf_slope_sqrt hb hb' hp
  have hs := Real.sqrt_pos.2 hb
  have hs1 : Real.sqrt b ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one,by linarith⟩
  have hbs : b≤Real.sqrt b := by
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1),Real.sq_sqrt hb.le]
  have hPC : hazard₂ (leafRoot b p)*rc b p≤24 :=
    (mul_le_mul hh hC hC0 (by norm_num)).trans_eq (by norm_num)
  have hpC0 : 0≤hazard₂ (leafRoot b p)*rc b p := mul_nonneg hh0 hC0
  refine ⟨?_,?_,?_⟩
  · have ha : |2-hazard₂ (leafRoot b p)*rc b p|≤26 := by
      apply abs_le.2
      constructor <;> linarith only [hPC,hpC0]
    have hnum : rc b p * |2-hazard₂ (leafRoot b p)*rc b p|≤156 :=
      (mul_le_mul hC ha (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    unfold rcc
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg hC0,div_le_div_iff₀ hd hs]
    have h₁ := mul_le_mul_of_nonneg_right hnum hs.le
    linarith only [h₁,hsd]
  · have hpro := mul_le_mul hPC hU hU0 (by norm_num : (0:ℝ)≤24)
    have hpro0 := mul_nonneg hpC0 hU0
    have hnum : |ru b p+b-hazard₂ (leafRoot b p)*rc b p*ru b p|≤76*Real.sqrt b := by
      apply abs_le.2
      constructor <;> linarith only [hpro,hpro0,hU,hU0,hbs,hb,hs]
    unfold rcu
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [hnum,hsd]
  · have hsq := pow_le_pow_left₀ hU0 hU 2
    have hnum := mul_le_mul hh hsq (sq_nonneg (ru b p)) (by norm_num : (0:ℝ)≤4)
    have hd' := mul_le_mul_of_nonneg_left hsd (show 0≤72*Real.sqrt b by positivity)
    unfold ruu
    rw [abs_div,abs_of_pos hd,abs_neg,abs_of_nonneg (mul_nonneg hh0 (sq_nonneg _)),
      div_le_iff₀ hd]
    nlinarith only [hnum,hd']

theorem hazard_product_upper {r : ℝ} (hr : r∈Ioo (0:ℝ) (1/2)) :
    hazard₂ r * hazard r ≤ r*(1+24*r) := by
  have h0 : 0≤r := hr.1.le
  have h1 : 0<1-r := by linarith [hr.2]
  have hc : (1/8:ℝ) ≤ (1-r)^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2)
      (show (1/2:ℝ)≤1-r by linarith [hr.2]) 3
    norm_num at h ⊢
    exact h
  have hh : 1/(1-r)^3 ≤ 1+24*r := by
    rw [div_le_iff₀ (pow_pos h1 3)]
    have hA : 1-(1-r)^3 ≤ 3*r := by
      nlinarith only [mul_nonneg (sq_nonneg r) (show 0≤3-r by linarith [hr.2])]
    have hB := mul_le_mul_of_nonneg_left hc (show 0≤24*r by positivity)
    linarith only [hA,hB]
  calc
    _ ≤ hazard₂ r*(r/(1-r)) :=
      mul_le_mul_of_nonneg_left (hazard_upper (by linarith [hr.2])) (sq_nonneg _)
    _ = r*(1/(1-r)^3) := by
      unfold hazard₂
      field_simp [h1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hh h0

/-- A lower bound independent of the bridge weight, despite the positive spike at one. -/
theorem rcc_lower {b : ℝ} (hb : 0<b) (hb' : b≤1/256) {p : ℝ × ℝ} (hp : p∈domain) :
    -792 ≤ rcc b p := by
  obtain ⟨hr,he⟩ := leaf_spec hb hb' hp
  obtain ⟨hd,hrd,_⟩ := leaf_slope hb hb' hp
  obtain ⟨hc0,hc6,_,_⟩ := leaf_first_bounds hb hb' hp
  let r := leafRoot b p
  let D := slope b p
  have h₁ : 0≤r := hr.1.le
  have h₂ : 0<1-r := by linarith [hr.2]
  have h₃ : 0<p.1 := by linarith [hp.1.1]
  have h₄ : 0<D := hd
  have hgap : hazard r = p.1*(r+b*p.2) := by
    change hazard r - p.1*r - p.1*b*p.2 = 0 at he
    linarith only [he]
  have hcD : 1-p.1≤D := by
    have h : (1:ℝ)≤(1-r)⁻¹ := by
      simpa using inv_anti₀ h₂ (show 1-r≤1 by linarith)
    change 1-p.1≤(1-r)⁻¹-p.1
    linarith only [h]
  have hR : r≤2*D := by change r/2≤D at hrd; linarith only [hrd]
  have hA : hazard₂ r*rc b p ≤ (2*(1+24*r))/p.1 := by
    have heq : rc b p = hazard r/(p.1*D) := by
      rw [hgap,rc, mul_div_mul_left _ _ h₃.ne']
    rw [heq, ← mul_div_assoc,div_le_div_iff₀ (mul_pos h₃ h₄) h₃]
    have hh := hazard_product_upper hr
    have hT := mul_le_mul_of_nonneg_right hR (show 0≤1+24*r by positivity)
    have hFinal := mul_le_mul_of_nonneg_right (hh.trans hT) h₃.le
    change hazard₂ r * hazard r * p.1 ≤ (2*(1+24*r))*(p.1*D)
    nlinarith only [hFinal]
  have hB : (2*(1+24*r))/p.1 ≤ 2+132*D := by
    rw [div_le_iff₀ h₃]
    have h1 := mul_le_mul_of_nonneg_left hp.1.1.le (show 0≤132*D by positivity)
    nlinarith only [hR,hcD,h1,h₄]
  have hh : -132*D ≤ 2-hazard₂ r*rc b p := by linarith only [hA.trans hB]
  have hm := mul_le_mul_of_nonneg_left hh hc0
  have hn := mul_le_mul_of_nonpos_right hc6 (show -132*D≤0 by linarith)
  unfold rcc
  rw [le_div_iff₀ hd]
  change (-792:ℝ)*D ≤ rc b p*(2-hazard₂ r*rc b p)
  linarith only [hm,hn]

#print axioms leaf_first_bounds
#print axioms leaf_second_bounds
#print axioms rcc_lower
end
end BJR
