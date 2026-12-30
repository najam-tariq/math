import Witness.LanfordRealFourthBound

namespace FeigenbaumTangency
open Set Function
noncomputable section

def integrateFromTip (f : ℝ→ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

@[simp] theorem integrateFromTip_zero (f : ℝ→ℝ) : integrateFromTip f 0=0 :=
  intervalIntegral.integral_same

theorem integrateFromTip_hasDerivAt {f : ℝ→ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (integrateFromTip f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter (hf.continuousAt)

theorem integrateFromTip_deriv {f : ℝ→ℝ} (hf : Continuous f) :
    deriv (integrateFromTip f)=f :=
  funext fun x => (integrateFromTip_hasDerivAt hf x).deriv

theorem integrateFromTip_smooth {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (integrateFromTip f) := by
  apply contDiff_infty_iff_deriv.mpr
  rw [integrateFromTip_deriv hf.continuous]
  exact ⟨fun x => (integrateFromTip_hasDerivAt hf.continuous x).differentiableAt,hf⟩

theorem integrateFromTip_add {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    integrateFromTip (f+g)=integrateFromTip f+integrateFromTip g := by
  funext x
  exact intervalIntegral.integral_add (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x)

theorem integrateFromTip_smul (a : ℝ) (f : ℝ→ℝ) :
    integrateFromTip (a • f)=a • integrateFromTip f := by
  funext x
  exact intervalIntegral.integral_const_mul a f

theorem integrateFromTip_even_to_odd {f : ℝ→ℝ} (he : Function.Even f) :
    Function.Odd (integrateFromTip f) := by
  intro x
  unfold integrateFromTip
  have h := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=x)
  rw [neg_zero,show (fun t => f (-t))=f from funext he] at h
  rw [intervalIntegral.integral_symm (a:= -x) (b:=0),←h]

theorem integrateFromTip_odd_to_even {f : ℝ→ℝ} (he : Function.Odd f) :
    Function.Even (integrateFromTip f) := by
  intro x
  unfold integrateFromTip
  have h := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=x)
  rw [neg_zero,show (fun t => f (-t))= -f from funext he] at h
  change (∫ t in (0:ℝ)..x, -(f t)) = _ at h
  rw [intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (a:= -x) (b:=0),←h,neg_neg]

theorem integrateFromTip_abs_le {f : ℝ→ℝ} {C x : ℝ} (hC : 0≤C)
    (hx : x∈Icc (-1:ℝ) 1) (hf : ∀ y∈Icc (-1:ℝ) 1, |f y|≤C) :
    |integrateFromTip f x|≤C := by
  have h0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by norm_num
  have hI : uIcc 0 x ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc h0 hx
  have hh : ‖∫ t in (0:ℝ)..x, f t‖≤C*|x-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hf t (hI (uIoc_subset_uIcc ht)))
  rw [Real.norm_eq_abs,sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right hC (abs_le.mpr hx))

def realFlatPrimitive (n : ℕ) (f : ℝ→ℝ) : ℝ→ℝ := (integrateFromTip^[n]) f

theorem realFlatPrimitive_smooth (n : ℕ) {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) :
    ContDiff ℝ shapeSmoothOrder (realFlatPrimitive n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    unfold realFlatPrimitive at *
    rw [Function.iterate_succ_apply']
    exact integrateFromTip_smooth ih

theorem realFlatPrimitive_iteratedDeriv (n j : ℕ) (hj : j≤n) {f : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) :
    iteratedDeriv j (realFlatPrimitive n f)=realFlatPrimitive (n-j) f := by
  induction j generalizing n with
  | zero => rw [Nat.sub_zero,iteratedDeriv_zero]
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have hnj : j≤n := by omega
    have hD : deriv (realFlatPrimitive (n+1) f)=realFlatPrimitive n f := by
      unfold realFlatPrimitive
      rw [Function.iterate_succ_apply']
      change deriv (integrateFromTip (realFlatPrimitive n f))=realFlatPrimitive n f
      exact integrateFromTip_deriv (realFlatPrimitive_smooth n hf).continuous
    rw [iteratedDeriv_succ',hD,ih n hnj,show n.succ-(j+1)=n-j by omega]

theorem realFlatPrimitive_jet_bound (n : ℕ) {f : ℝ→ℝ} {C : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hC : 0≤C)
    (hb : ∀ x∈Icc (-1:ℝ) 1, |f x|≤C) :
    FiniteJetBound n (realFlatPrimitive n f) (Icc (-1:ℝ) 1) C := by
  have hBound (m : ℕ) : ∀ x∈Icc (-1:ℝ) 1, |realFlatPrimitive m f x|≤C := by
    induction m with
    | zero => exact hb
    | succ m ih =>
      unfold realFlatPrimitive at *
      rw [Function.iterate_succ_apply']
      exact fun x hx => integrateFromTip_abs_le hC hx ih
  intro j hj x hx
  rw [realFlatPrimitive_iteratedDeriv n j hj hf]
  exact hBound _ x hx

theorem realFlatPrimitive_add (n : ℕ) {f g : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g) :
    realFlatPrimitive n (f+g)=realFlatPrimitive n f+realFlatPrimitive n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsucc (h : ℝ→ℝ) : realFlatPrimitive (n+1) h=integrateFromTip (realFlatPrimitive n h) :=
      Function.iterate_succ_apply' _ _ _
    rw [hsucc,hsucc,hsucc,ih]
    exact integrateFromTip_add (realFlatPrimitive_smooth n hf).continuous (realFlatPrimitive_smooth n hg).continuous

theorem realFlatPrimitive_smul (n : ℕ) (a : ℝ) (f : ℝ→ℝ) :
    realFlatPrimitive n (a • f)=a • realFlatPrimitive n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsucc (h : ℝ→ℝ) : realFlatPrimitive (n+1) h=integrateFromTip (realFlatPrimitive n h) :=
      Function.iterate_succ_apply' _ _ _
    rw [hsucc,hsucc,ih,integrateFromTip_smul]

/-- Four tip-normalized primitives take an even continuous
top jet to an even fourth jet with unit norm bound. Here
the input is smooth; the bound requires only its values. -/
theorem realFlatPrimitive_four_even {f : ℝ→ℝ} (hf : Function.Even f) :
    Function.Even (realFlatPrimitive 4 f) :=
  integrateFromTip_odd_to_even (integrateFromTip_even_to_odd
    (integrateFromTip_odd_to_even (integrateFromTip_even_to_odd hf)))

theorem realFlatPrimitive_succ_at_tip (n : ℕ) (f : ℝ→ℝ) :
    realFlatPrimitive (n+1) f 0=0 := by
  unfold realFlatPrimitive
  rw [Function.iterate_succ_apply',integrateFromTip_zero]

theorem realFlatPrimitive_recovers {f : ℝ→ℝ} (hf : ContDiff ℝ shapeSmoothOrder f) (n : ℕ)
    (h0 : ∀ j<n, iteratedDeriv j f 0=0) :
    realFlatPrimitive n (iteratedDeriv n f)=f := by
  induction n generalizing f with
  | zero => simp only [realFlatPrimitive,Function.iterate_zero_apply,iteratedDeriv_zero]
  | succ n ih =>
    have hd : ContDiff ℝ shapeSmoothOrder (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hD (j : ℕ) (hj : j<n) : iteratedDeriv j (deriv f) 0=0 := by
      rw [←iteratedDeriv_succ']
      exact h0 _ (by omega)
    have hF0 : f 0=0 := by simpa only [iteratedDeriv_zero] using h0 0 (by omega)
    rw [iteratedDeriv_succ']
    change (integrateFromTip^[n+1]) (iteratedDeriv n (deriv f))=f
    rw [Function.iterate_succ_apply']
    change integrateFromTip (realFlatPrimitive n (iteratedDeriv n (deriv f)))=f
    rw [ih hd hD]
    funext x
    unfold integrateFromTip
    have hh : ContDiff ℝ 1 f := hf.of_le (by simp [shapeSmoothOrder])
    rw [intervalIntegral.integral_deriv_of_contDiffOn_uIcc hh.contDiffOn,hF0,sub_zero]

#print axioms realFlatPrimitive_jet_bound
#print axioms realFlatPrimitive_recovers

end
end FeigenbaumTangency
