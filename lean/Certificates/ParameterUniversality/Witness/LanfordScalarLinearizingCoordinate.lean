import Witness.LanfordActualExpandingCurve
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace FeigenbaumTangency
open Set Function Filter Asymptotics
open scoped Topology
noncomputable section

private theorem inverse_window {f : ℝ→ℝ} {r lam : ℝ}
    (hr : 0< r) (hLam : (7:ℝ)/2≤ lam) (h0 : f 0=0)
    (hCont : ContinuousOn f (Icc (-r) r))
    (hD : ∀ x y : ℝ, |x|≤ r → |y|≤ r →
      |f x-f y-lam*(x-y)|≤(1:ℝ)/100*|x-y|) :
    ∃ b : ℝ→ℝ, ∀ x : ℝ, |x|≤ r → f (b x)=x ∧ |b x|≤(lam-1/100)⁻¹*|x| := by
  let m := lam-1/100
  have hm : 1 < m := by dsimp [m]; linarith only [hLam]
  have hs (x y : ℝ) (hx : |x|≤ r) (hy : |y|≤ r) (hxy : y≤ x) :
      m*(x-y)≤ f x-f y := by
    have h := hD x y hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    have h' := (abs_le.mp h).1
    dsimp [m]
    linarith only [h']
  have hmr : r≤ m*r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm.le hr.le
  have hfU : r≤ f r := by
    have h := hs r 0 (by rw [abs_of_pos hr]) (by simpa using hr.le) hr.le
    simp only [h0,sub_zero] at h
    exact hmr.trans h
  have hfL : f (-r)≤ -r := by
    have h := hs 0 (-r) (by simpa using hr.le) (by simp [abs_of_pos hr]) (neg_nonpos.mpr hr.le)
    simp [h0] at h
    linarith only [h,hmr]
  have hEx (x : ℝ) (hx : |x|≤ r) : ∃ y∈Icc (-r) r, f y=x :=
    intermediate_value_Icc (by linarith only [hr]) hCont
      ⟨hfL.trans (abs_le.mp hx).1,(abs_le.mp hx).2.trans hfU⟩
  let b := fun x : ℝ => if hx : |x|≤ r then (hEx x hx).choose else 0
  refine ⟨b,fun x hx => ?_⟩
  have hh : b x∈Icc (-r) r ∧ f (b x)=x := by
    simpa only [b,dif_pos hx] using (hEx x hx).choose_spec
  have hB : |b x|≤ r := abs_le.mpr hh.1
  refine ⟨hh.2,?_⟩
  have hQ := hD (b x) 0 hB (by simpa using hr.le)
  rw [h0,hh.2,sub_zero,sub_zero] at hQ
  have hT := abs_add_le (lam*b x-x) x
  rw [sub_add_cancel,abs_mul,abs_of_pos (by linarith only [hLam] : 0< lam),abs_sub_comm] at hT
  have hM : m*|b x|≤|x| := by dsimp [m]; linarith only [hT,hQ]
  rw [show (lam-1/100)⁻¹*|x|=|x|/m from (div_eq_inv_mul ..).symm,
    le_div_iff₀ (zero_lt_one.trans hm),mul_comm]
  exact hM

/-- Rescaling backward parameters gives a convergent geometric sequence of
corrections. The limit obeys the exact inverse scaling equation and has
a quadratic deviation from the original local parameter. -/
theorem local_inverse_linearizing_coordinate {f : ℝ→ℝ} {r lam M : ℝ}
    (hr : 0< r) (hLam : (7:ℝ)/2≤ lam) (hM : 0≤ M) (h0 : f 0=0)
    (hCont : ContinuousOn f (Icc (-r) r))
    (hD : ∀ x y : ℝ, |x|≤ r → |y|≤ r →
      |f x-f y-lam*(x-y)|≤(1:ℝ)/100*|x-y|)
    (hQ : ∀ x : ℝ, |x|≤ r → |f x-lam*x|≤ M*x^2) :
    ∃ (b κ : ℝ→ℝ) (C : ℝ), 0≤ C ∧
      ∀ x : ℝ, |x|≤ r →
        f (b x)=x ∧ |b x|≤(lam-1/100)⁻¹*|x| ∧
        Tendsto (fun n : ℕ => lam^n*(b^[n]) x) atTop (𝓝 (κ x)) ∧
        κ (b x)=lam⁻¹*κ x ∧
        ∀ n : ℕ, |lam^n*(b^[n]) x-κ x|≤ C*x^2*(lam*((lam-1/100)⁻¹)^2)^n := by
  obtain ⟨b,hb⟩ := inverse_window hr hLam h0 hCont hD
  let q := (lam-1/100)⁻¹
  let ρ := lam*q^2
  have hlam : 0< lam := by linarith only [hLam]
  have hc : 1<(lam-1/100) := by linarith only [hLam]
  have hcp : 0<(lam-1/100) := zero_lt_one.trans hc
  have hq : 0< q := inv_pos.mpr hcp
  have hq₁ : q≤1 := ((inv_lt_one₀ hcp).2 hc).le
  have hρ : 0≤ρ := mul_nonneg hlam.le (sq_nonneg _)
  have hρ₁ : ρ<1 := by
    change lam*((lam-1/100)⁻¹)^2<1
    rw [inv_pow,←div_eq_mul_inv,div_lt_one (sq_pos_of_pos hcp)]
    nlinarith only [hLam,sq_nonneg (lam-7/2)]
  let s := fun (x : ℝ) (n : ℕ) => lam^n*(b^[n]) x
  let C := M*q^2*(1-ρ)⁻¹
  have hC : 0≤ C := by dsimp only [C]; positivity [sub_pos.mpr hρ₁]
  have hBack (x : ℝ) (hx : |x|≤ r) (n : ℕ) : |(b^[n]) x|≤ q^n*|x| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hr' : q^n*|x|≤r := (mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hq.le hq₁)).trans hx
      rw [iterate_succ_apply']
      exact (((hb _ (ih.trans hr')).2.trans (mul_le_mul_of_nonneg_left ih hq.le))).trans_eq
        (by rw [pow_succ]; ring)
  have hBnd (x : ℝ) (hx : |x|≤ r) (n : ℕ) : |(b^[n]) x|≤ r :=
    (hBack x hx n).trans ((mul_le_of_le_one_left (abs_nonneg x) (pow_le_one₀ hq.le hq₁)).trans hx)
  have hStep (x : ℝ) (hx : |x|≤ r) (n : ℕ) :
      dist (s x n) (s x (n+1))≤(M*q^2*x^2)*ρ^n := by
    have h := hQ ((b^[n+1]) x) (hBnd x hx (n+1))
    have he : f ((b^[n+1]) x)=(b^[n]) x := by
      rw [iterate_succ_apply']
      exact (hb _ (hBnd x hx n)).1
    rw [he] at h
    rw [Real.dist_eq]
    change |lam^n*(b^[n]) x-lam^(n+1)*(b^[n+1]) x|≤_
    rw [pow_succ,mul_assoc (lam^n) lam ((b^[n+1]) x),←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hlam.le _)]
    have hSq : ((b^[n+1]) x)^2≤(q^(n+1)*|x|)^2 := by
      rw [←sq_abs ((b^[n+1]) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBack x hx (n+1)) 2
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hSq hM))
      (pow_nonneg hlam.le _)).trans_eq ?_
    dsimp only [ρ]
    rw [pow_succ q n]
    simp only [mul_pow,sq_abs]
    rw [pow_right_comm q 2 n]
    ring
  have hSum (x : ℝ) : Summable (fun n : ℕ => (M*q^2*x^2)*ρ^n) :=
    (summable_geometric_of_lt_one hρ hρ₁).mul_left _
  have hEx (x : ℝ) (hx : |x|≤ r) : ∃ y, Tendsto (s x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (hStep x hx) (hSum x))
  let κ := fun x => if hx : |x|≤ r then (hEx x hx).choose else 0
  have hκ (x : ℝ) (hx : |x|≤ r) : Tendsto (s x) atTop (𝓝 (κ x)) := by
    simp only [κ,dif_pos hx]
    exact (hEx x hx).choose_spec
  refine ⟨b,κ,C,hC,fun x hx => ⟨(hb x hx).1,(hb x hx).2,hκ x hx,?_,fun n => ?_⟩⟩
  · have hbR : |b x|≤ r :=
      ((hb x hx).2.trans (mul_le_of_le_one_left (abs_nonneg _) hq₁)).trans hx
    have hTail := (hκ x hx).comp (tendsto_add_atTop_nat 1)
    have he : (fun n : ℕ => lam⁻¹*s x (n+1))=s (b x) := by
      funext n
      dsimp only [s]
      rw [iterate_succ_apply,pow_succ,show lam⁻¹*(lam^n*lam*((b^[n]) (b x)))=
        (lam⁻¹*lam)*lam^n*((b^[n]) (b x)) by ring,inv_mul_cancel₀ hlam.ne',one_mul]
    have hT : Tendsto (fun n : ℕ => lam⁻¹*s x (n+1)) atTop (𝓝 (lam⁻¹*κ x)) :=
      Tendsto.const_mul lam⁻¹ hTail
    rw [he] at hT
    exact tendsto_nhds_unique (hκ _ hbR) hT
  · have h := dist_le_tsum_of_dist_le_of_tendsto _ (hStep x hx) (hSum x) (hκ x hx) n
    rw [Real.dist_eq] at h
    refine h.trans_eq ?_
    calc
      _ = ∑' j : ℕ, ((M*q^2*x^2)*ρ^n)*ρ^j := by
        apply tsum_congr
        intro j
        rw [pow_add]
        ring
      _ = _ := by
        rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ₁]
        dsimp [C]
        ring

private theorem quadratic_identity_derivative {κ : ℝ→ℝ} {r C : ℝ} (hr : 0<r)
    (h : ∀ x : ℝ, |x|≤r → |x-κ x|≤C*x^2) :
    HasDerivAt κ 1 0 := by
  have h0 : κ 0=0 := by
    have hh := h 0 (by simpa using hr.le)
    simp only [zero_sub,abs_neg,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,abs_nonpos_iff] at hh
    exact hh
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add,h0,sub_zero,smul_eq_mul,mul_one]
  apply isLittleO_iff.2
  intro ε hε
  have hSmall := ((isLittleO_pow_id (𝕜:=ℝ) (n:=2) (by decide)).const_mul_left C).bound hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr,hSmall] with x hx hRest
  have hx' : |x|≤r := (show |x|<r by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hx).le
  change ‖κ x-x‖≤ε*‖x‖
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (h x hx').trans ((le_abs_self (C*x^2)).trans (by simpa only [Real.norm_eq_abs] using hRest))

/-- The exact local Lanford branch has an inverse scaling coordinate with
a geometric finite-backward-iterate error. No forward endpoint crossing
or identification of the signed time curves is assumed. -/
theorem exists_lanford_actual_inverse_scaling :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedReturn p=p ∧
      ∃ (lam : ℝ) (e : WienerCoeffs) (Γ : ℝ → WienerCoeffs) (r : ℝ) (b κ : ℝ→ℝ) (C : ℝ),
        (7:ℝ)/2≤ lam ∧ 0< r ∧ 0≤ C ∧ Γ 0=p ∧ HasDerivAt Γ e 0 ∧ e 0≠0 ∧
        HasDerivAt (fun t => lanfordRealCoeffMap (Γ t) 1) (-(e 0/10)) 0 ∧
        HasDerivAt κ 1 0 ∧
        ∀ x : ℝ, |x|≤ r →
          |b x|≤(lam-1/100)⁻¹*|x| ∧
          lanfordWeightedReturn (Γ (b x))=Γ x ∧
          Tendsto (fun n : ℕ => lam^n*(b^[n]) x) atTop (𝓝 (κ x)) ∧
          κ (b x)=lam⁻¹*κ x ∧
          ∀ n : ℕ, |lam^n*(b^[n]) x-κ x|≤ C*x^2*(lam*((lam-1/100)⁻¹)^2)^n := by
  obtain ⟨p,hp,_,hFix,lam,ell,e,A,r,Γ,M,hr,hM,hlam,_,hHead,_,hΓ0,hΓD,_,
    hEnd,_,_,_,hQ,hD,hSize,hInv,_⟩ := exists_lanford_actual_expanding_curve
  let f := fun x => ell (lanfordWeightedReturn (Γ x)-p)
  let s := r/2
  have hs : 0< s := half_pos hr
  have hsr : s≤ r := half_le_self hr.le
  have h0 : f 0=0 := by simp only [f,hΓ0,hFix,sub_self,map_zero]
  have hlam₀ : 0≤ lam := by linarith only [hlam]
  have hL : LipschitzOnWith ⟨lam+1/100,by positivity⟩ f (Icc (-s) s) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    have h := hD x y ((abs_le.mpr hx).trans hsr) ((abs_le.mpr hy).trans hsr)
    change |f x-f y-lam*(x-y)|≤_ at h
    simp only [Real.norm_eq_abs,NNReal.coe_mk]
    have hh := abs_add_le (f x-f y-lam*(x-y)) (lam*(x-y))
    rw [sub_add_cancel,abs_mul,abs_of_nonneg hlam₀] at hh
    exact (hh.trans (add_le_add h le_rfl)).trans_eq (by ring)
  obtain ⟨b,κ,C,hC,hAll⟩ := local_inverse_linearizing_coordinate hs hlam hM h0 hL.continuousOn
    (fun x y hx hy => hD x y (hx.trans hsr) (hy.trans hsr))
    (fun x hx => (hQ x (hx.trans hsr)).2)
  have hm : 1<(lam-1/100) := by linarith only [hlam]
  have hm₀ : 0<(lam-1/100) := zero_lt_one.trans hm
  have hq : (lam-1/100)⁻¹≤1 := ((inv_lt_one₀ hm₀).2 hm).le
  have hκD : HasDerivAt κ 1 0 := quadratic_identity_derivative hs (fun x hx => by
    simpa only [iterate_zero_apply,pow_zero,one_mul,mul_one] using (hAll x hx).2.2.2.2 0)
  refine ⟨p,hp,hFix,lam,e,Γ,s,b,κ,C,hlam,hs,hC,hΓ0,hΓD,hHead,hEnd,hκD,fun x hx => ?_⟩
  obtain ⟨hfx,hbx,hLim,hκ,hTail⟩ := hAll x hx
  have hSmall : |b x| ≤ s :=
    (hbx.trans (mul_le_of_le_one_left (abs_nonneg _) hq)).trans hx
  have hSize' : ‖A (lanfordWeightedReturn (Γ (b x))-p)‖≤ r := by
    apply (hSize _ (hSmall.trans hsr)).trans
    have hRatio : (lam+1/100)*(lam-1/100)⁻¹≤2 := by
      rw [←div_eq_mul_inv,div_le_iff₀ hm₀]
      linarith only [hlam]
    calc
      _ ≤ (lam+1/100)*((lam-1/100)⁻¹*|x|) := mul_le_mul_of_nonneg_left hbx (by positivity)
      _ = ((lam+1/100)*(lam-1/100)⁻¹)*|x| := by ring
      _ ≤ 2*|x| := mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)
      _ ≤ r := by dsimp [s] at hx; linarith only [hx]
  have hf : lanfordWeightedReturn (Γ (b x))=Γ (f (b x)) :=
    hInv _ (hSmall.trans (by dsimp [s]; norm_num [backwardOrbitRate]; linarith only [hr])) hSize'
  exact ⟨hbx,hf.trans (congrArg Γ hfx),hLim,hκ,hTail⟩

#print axioms local_inverse_linearizing_coordinate
#print axioms exists_lanford_actual_inverse_scaling
end
end FeigenbaumTangency
