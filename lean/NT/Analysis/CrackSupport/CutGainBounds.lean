import NT.Analysis.CrackSupport.RefitInsertion

open Set Real
open scoped Topology

namespace MumfordShah
noncomputable section

theorem one_lt_cothR {x : ℝ} (hx : 0<x) : 1<cothR x := by
  rw [cothR,lt_div_iff₀ (sinh_pos_iff.mpr hx),one_mul]
  have he := cosh_sub_sinh x
  linarith only [he,exp_pos (-x)]

theorem cothR_le_one_add_inv {x : ℝ} (hx : 0<x) : cothR x ≤ 1+1/x := by
  have hs : 0<sinh x := sinh_pos_iff.mpr hx
  have hE := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (exp_pos (-x)).le
  rw [← exp_add,show 2*x+(-x)=x by ring] at hE
  have he : x*(exp (-x)) ≤ sinh x := by rw [sinh_eq]; nlinarith only [hE]
  rw [cothR,div_le_iff₀ hs,add_mul,one_mul]
  apply le_of_sub_nonpos
  rw [show cosh x-(sinh x+1/x*sinh x) = (cosh x-sinh x)-sinh x/x by ring,cosh_sub_sinh]
  exact sub_nonpos.mpr ((le_div_iff₀ hx).mpr (by simpa only [mul_comm] using he))

theorem adjacentCoth_upper {d L R : ℝ} (hd : 0<d) (hd₁ : d≤1) (hL : d≤L) (hR : d≤R) :
    cothR L+cothR R ≤ 4/d := by
  have h₁ := cothR_le_one_add_inv (hd.trans_le hL)
  have h₂ := cothR_le_one_add_inv (hd.trans_le hR)
  have hL' := one_div_le_one_div_of_le hd hL
  have hR' := one_div_le_one_div_of_le hd hR
  have h₀ : 1 ≤ 1/d := (le_div_iff₀ hd).mpr (by simpa using hd₁)
  have hf : (4:ℝ)/d = 4*(1/d) := by ring
  linarith only [h₁,h₂,hL',hR',h₀,hf]

theorem half_le_tanh_of_one_le {x : ℝ} (hx : 1≤x) : (1:ℝ)/2 ≤ tanh x := by
  rw [tanh_eq,le_div_iff₀ (add_pos (exp_pos _) (exp_pos _))]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (exp_pos (-x)).le
  rw [← exp_add,show 2*x+(-x)=x by ring] at hh
  have hm := mul_le_mul_of_nonneg_right hx (exp_pos (-x)).le
  nlinarith only [hh,hm]

/-- The exponential barrier for the slope of an unbroken Neumann fit.
The sign s chooses distance from either endpoint along the same interval. -/
theorem neumann_slope_distance {μ a b B s z : ℝ} (hμ : 0<μ) (hab : a<b)
    (hB : 0≤B) (hs : s^2=1) (hz : ∀ t ∈ Icc a b, 0≤ s*(t-z))
    {G Gd : ℝ → ℝ} {u : Piece} (hu : Fitted μ G u a b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (Gd t) t)
    (hGB : ∀ t ∈ Icc a b, Gd t≤B) (ha : u.d a=0) (hb : u.d b=0) :
    ∀ x ∈ Icc a b, u.d x ≤ B*μ*(s*(x-z)) := by
  let E (x : ℝ) := exp (-μ*(s*(x-z)))
  let w (x : ℝ) := B*(1-E x)
  let d (x : ℝ) := B*μ*s*E x
  let D (x : ℝ) := μ^2*(u.f x-G x)
  have hE (x : ℝ) : HasDerivAt E ((-μ*s)*E x) x := by
    have h := ((((hasDerivAt_id x).sub_const z).const_mul s).const_mul (-μ)).exp
    convert h using 1
    simp [E]
    ring
  have hw (x : ℝ) : HasDerivAt w (d x) x := by
    convert (((hE x).const_sub 1).const_mul B) using 1
    unfold d
    ring
  have hd (x : ℝ) : HasDerivAt d (μ^2*(w x-B)) x := by
    convert ((hE x).const_mul (B*μ*s)) using 1
    dsimp only [w]
    calc
      μ^2*(B*(1-E x)-B) = -B*μ^2*s^2*E x := by rw [hs]; ring
      _ = _ := by ring
  have hV (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt u.d (D x) x :=
    hu x (uIcc_of_le hab.le ▸ hx)
  have hD (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt D (μ^2*(u.d x-Gd x)) x :=
    ((u.derivative x).sub (hG x hx)).const_mul _
  have hWp (x : ℝ) (hx : x ∈ Icc a b) : 0≤w x := by
    have he : E x ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (hz x hx)
    exact mul_nonneg hB (sub_nonneg.mpr he)
  have h₂ (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => d x-D x) (μ^2*((w t-u.d t)-(B-Gd t))) t := by
    convert (hd t).sub (hD t ht) using 1
    ring
  have hm := interval_ode_nonnegative hab (sq_pos_of_pos hμ)
    (fun t ht => (hw t).sub (hV t ht)) h₂ (fun t ht => sub_nonneg.mpr (hGB t ht))
    (Or.inl ⟨by change 0≤w a-u.d a; rw [ha,sub_zero]; exact hWp a ⟨le_rfl,hab.le⟩,
      by change 0≤w b-u.d b; rw [hb,sub_zero]; exact hWp b ⟨hab.le,le_rfl⟩⟩)
  intro x hx
  have hn : 1-E x ≤ μ*(s*(x-z)) := by
    have he := Real.add_one_le_exp (-μ*(s*(x-z)))
    change _ ≤ E x at he
    linarith only [he]
  exact (sub_nonneg.mp (hm x hx)).trans (by
    have h := mul_le_mul_of_nonneg_left hn hB
    simpa only [mul_assoc] using h)

theorem middleRefit_slope_near_ends {μ a b x : ℝ} (hμ : 0<μ) (hab : a<b) (j : ℕ)
    (hx : x ∈ Icc a b) :
    (middleRefit μ j a b).d x ≤ 2*μ*(x-a) ∧
      (middleRefit μ j a b).d x ≤ 2*μ*(b-x) := by
  let G := liftedTrial j
  have hU := neumannRefit_fitted μ a b G.continuous
  have h₁ (t : ℝ) (_ : t ∈ Icc a b) : HasDerivAt G.f (G.d t) t := G.derivative t
  have h₂ (t : ℝ) (_ : t ∈ Icc a b) : G.d t ≤ 2 := (liftedSlope_bounds j t).2.le
  obtain ⟨ha,hb⟩ := neumannRefit_endpoints hμ hab G.continuous
  have hL := neumann_slope_distance (s := 1) (z := a) hμ hab (by norm_num)
    (by norm_num) (fun t ht => by simpa only [one_mul] using sub_nonneg.mpr ht.1) hU h₁ h₂ ha hb x hx
  have hR := neumann_slope_distance (s := -1) (z := b) hμ hab (by norm_num)
    (by norm_num) (fun t ht => by rw [neg_one_mul,neg_sub]; exact sub_nonneg.mpr ht.2) hU h₁ h₂ ha hb x hx
  exact ⟨by simpa only [one_mul] using hL, by simpa only [neg_one_mul,neg_sub] using hR⟩

theorem jump_lower_of_gain {μ v S : ℝ} (hμ : 0<μ) (hS : 1≤S)
    (hgain : 1/μ ≤ v^2*S/μ) : 1/μ ≤ |v| * S/μ := by
  have h₁ := (le_div_iff₀ hμ).mp hgain
  rw [div_mul_cancel₀ _ hμ.ne'] at h₁
  have h₂ : 1 ≤ (|v| *S)^2 := by
    rw [mul_pow,sq_abs]
    have h := mul_le_mul_of_nonneg_left hS (mul_nonneg (sq_nonneg v) (le_trans zero_le_one hS))
    have h' : v^2*S ≤ v^2*S^2 := by nlinarith only [h]
    exact h₁.trans h'
  have hh : 1 ≤ |v| *S := by
    by_contra! h
    have hh' := mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (abs_nonneg v) (zero_le_one.trans hS))
    nlinarith only [h,h₂,hh']
  exact div_le_div_of_nonneg_right hh hμ.le

/-- The gain from reinserting a cut at x forces both incident arc lengths
to be at least 1/(16 μ). The derivative is the deleted, unbroken fit. -/
theorem adjacent_spacing_of_gain {μ a x b : ℝ} (hμ : 0<μ) (ha : a<x) (hb : x<b) (j : ℕ)
    (hg : 1/μ ≤ ((middleRefit μ j a b).d x)^2 *
      (cothR (μ*(x-a))+cothR (μ*(b-x)))/μ) :
    1/(16*μ) ≤ x-a ∧ 1/(16*μ) ≤ b-x := by
  let d := min (x-a) (b-x)
  let v := (middleRefit μ j a b).d x
  let S := cothR (μ*(x-a))+cothR (μ*(b-x))
  have hS : 0≤S := by
    have h₁ := one_lt_cothR (mul_pos hμ (sub_pos.mpr ha))
    have h₂ := one_lt_cothR (mul_pos hμ (sub_pos.mpr hb))
    dsimp [S]
    linarith only [h₁,h₂]
  have hδ : 0<d := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have h₁ : d≤x-a := min_le_left _ _
  have h₂ : d≤b-x := min_le_right _ _
  suffices h : 1/(16*μ) ≤ d from ⟨h.trans h₁,h.trans h₂⟩
  have hmd : 0<μ*d := mul_pos hμ hδ
  apply (div_le_iff₀ (by positivity : 0<16*μ)).mpr
  by_cases hh : μ*d≤1
  · have hSS : S ≤ 4/(μ*d) := adjacentCoth_upper hmd hh
      (mul_le_mul_of_nonneg_left h₁ hμ.le) (mul_le_mul_of_nonneg_left h₂ hμ.le)
    have hx : x ∈ Icc a b := ⟨ha.le,hb.le⟩
    obtain ⟨hL,hR⟩ := middleRefit_slope_near_ends hμ (ha.trans hb) j hx
    have hv₀ : 0≤v := (middleRefit_slope_bounds hμ (ha.trans hb) j x hx).1
    have hv : v ≤ 2*μ*d := by
      change _ ≤ _ * min (x-a) (b-x)
      by_cases h : x-a ≤ b-x
      · rw [min_eq_left h]
        exact hL
      · rw [min_eq_right (le_of_not_ge h)]
        exact hR
    have hvs := pow_le_pow_left₀ hv₀ hv 2
    have hprod := mul_le_mul hvs hSS hS (sq_nonneg (2*μ*d))
    have hg' : 1 ≤ v^2*S := by
      have he := (le_div_iff₀ hμ).mp hg
      rwa [div_mul_cancel₀ _ hμ.ne'] at he
    have heq : (2*μ*d)^2*(4/(μ*d)) = d*(16*μ) := by field_simp; ring
    linarith only [hg',hprod,heq]
  · nlinarith only [lt_of_not_ge hh]

#print axioms half_le_tanh_of_one_le
#print axioms middleRefit_slope_near_ends
#print axioms jump_lower_of_gain
#print axioms adjacent_spacing_of_gain

end
end MumfordShah
