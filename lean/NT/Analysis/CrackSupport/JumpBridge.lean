import NT.Analysis.CrackSupport.RefitWeak

namespace MumfordShah

open Set MeasureTheory

/-- The exact Cauchy–Schwarz bound for displacement across a finite-energy
uncut segment, proved by subtracting its mean slope. -/
theorem SegmentFit.displacement_sq_le {a b : ℝ} (hab : a<b) (u : SegmentFit a b) :
    (u.f b-u.f a)^2 ≤ (b-a)*(∫ x in a..b, (u.d x)^2) := by
  let t := (u.f b-u.f a)/(b-a)
  have H := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hab.le
    (fun x => sq_nonneg (u.d x-t))
  have hd : (∫ x in a..b, u.d x) = u.f b-u.f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le u.cont u.derivative u.d_int
  have he : (fun x => (u.d x-t)^2) = fun x => (u.d x)^2-2*t*u.d x+t^2 := by
    funext x
    ring
  have hi : IntervalIntegrable (fun x => (u.d x)^2-2*t*u.d x) volume a b :=
    u.sq_int.sub (u.d_int.const_mul (2*t))
  have ht : IntervalIntegrable (fun _ : ℝ => t^2) volume a b :=
    continuous_const.intervalIntegrable a b
  have h₂ : IntervalIntegrable (fun x => 2*t*u.d x) volume a b :=
    u.d_int.const_mul (2*t)
  simp only at H
  rw [show (∫ x in a..b, (u.d x-t)^2) = ∫ x in a..b, (u.d x)^2-2*t*u.d x+t^2
        from congrArg (fun f : ℝ→ℝ => ∫ x in a..b, f x) he,
    intervalIntegral.integral_add hi ht,
    intervalIntegral.integral_sub u.sq_int h₂,
    intervalIntegral.integral_const_mul,hd,intervalIntegral.integral_const,smul_eq_mul] at H
  have hT : (b-a)*t = u.f b-u.f a := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hab.ne']
  have hp := mul_nonneg (sub_nonneg.mpr hab.le) H
  calc
    (u.f b-u.f a)^2 = ((b-a)*t)^2 := by rw [hT]
    _ ≤ _ := by
      rw [← hT] at hp
      nlinarith only [hp]

theorem displacement_sq_le {a b : ℝ} (hab : a<b) (u : Piece) :
    (u.f b-u.f a)^2 ≤ (b-a)*(∫ x in a..b, (u.d x)^2) :=
  (u.segment a b).displacement_sq_le hab

/-- An integrable error with small integral has a nearby
sample no larger than twice its allowed mean. -/
theorem sample_of_small_integral_weak {a b ε J : ℝ} (hab : a<b) (hJ : 0<J)
    {f : ℝ→ℝ} (hf : IntervalIntegrable f volume a b) (hI : (∫ x in a..b, f x)≤ε)
    (hε : ε=(b-a)*J/16) :
    ∃ x ∈ Icc a b, f x≤J/8 := by
  by_contra! h
  have hconst : IntervalIntegrable (fun _ : ℝ => J/8) volume a b :=
    continuous_const.intervalIntegrable a b
  have hI' := intervalIntegral.integral_mono_on hab.le hconst
    hf (fun x hx => (h x hx).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI'
  rw [hε] at hI
  nlinarith only [hI,hI',mul_pos (sub_pos.mpr hab) hJ]

theorem sample_of_small_integral {a b ε J : ℝ} (hab : a<b) (hJ : 0<J)
    {f : ℝ→ℝ} (hf : Continuous f) (hI : (∫ x in a..b, f x)≤ε)
    (hε : ε=(b-a)*J/16) :
    ∃ x ∈ Icc a b, f x≤J/8 :=
  sample_of_small_integral_weak hab hJ (hf.intervalIntegrable _ _) hI hε

/-- Section 3's sharp-scale obstruction: a single finite-energy slice within
L¹ error ε of two slope-bounded pieces separated by J must pay at least
J³/(128ε) of horizontal Dirichlet energy on the length-2w window. -/
theorem jump_bridge_energy_weak {c w J ε l r : ℝ} (hw : 0<w) (hJ : 0<J)
    (hε : ε=w*J/16) (hsmall : w≤J/16) (hjump : |r-l|=J)
    (u : SegmentFit (c-w) (c+w)) {gL gR : ℝ→ℝ} (hL : Continuous gL) (hR : Continuous gR)
    (hsL : ∀ x∈Icc (c-w) c, |gL x-l|≤2*|x-c|)
    (hsR : ∀ x∈Icc c (c+w), |gR x-r|≤2*|x-c|)
    (hclose : (∫ x in (c-w)..c, |u.f x-gL x|) + (∫ x in c..(c+w), |u.f x-gR x|) ≤ ε) :
    J^3/(128*ε) ≤ ∫ x in (c-w)..(c+w), (u.d x)^2 := by
  have hca : c-w<c := by linarith
  have hcb : c<c+w := by linarith
  have hLc : IntervalIntegrable (fun x => |u.f x-gL x|) volume (c-w) c :=
    (((u.cont.mono (Icc_subset_Icc le_rfl hcb.le)).sub hL.continuousOn).abs).intervalIntegrable_of_Icc hca.le
  have hRc : IntervalIntegrable (fun x => |u.f x-gR x|) volume c (c+w) :=
    (((u.cont.mono (Icc_subset_Icc hca.le le_rfl)).sub hR.continuousOn).abs).intervalIntegrable_of_Icc hcb.le
  have hL0 := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hca.le
    (fun x => abs_nonneg (u.f x-gL x))
  have hR0 := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hcb.le
    (fun x => abs_nonneg (u.f x-gR x))
  obtain ⟨a,ha,ha'⟩ := sample_of_small_integral_weak (ε:=ε) hca hJ hLc
    (by linarith only [hclose,hR0]) (by rw [hε]; ring)
  obtain ⟨b,hb,hb'⟩ := sample_of_small_integral_weak (ε:=ε) hcb hJ hRc
    (by linarith only [hclose,hL0]) (by rw [hε]; ring)
  have hLa := hsL a ha
  have hRb := hsR b hb
  rw [abs_of_nonpos (sub_nonpos.mpr ha.2)] at hLa
  rw [abs_of_nonneg (sub_nonneg.mpr hb.1)] at hRb
  have ha'' : |u.f a-l|≤J/4 := by
    rw [show u.f a-l = (u.f a-gL a)+(gL a-l) by ring]
    exact (abs_add_le _ _).trans (by linarith only [ha',hLa,ha.1,hsmall])
  have hb'' : |r-u.f b|≤J/4 := by
    rw [abs_sub_comm,show u.f b-r = (u.f b-gR b)+(gR b-r) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hb',hRb,hb.2,hsmall])
  have hdis : J/2≤|u.f b-u.f a| := by
    have hi := abs_add_le (r-u.f b) ((u.f b-u.f a)+(u.f a-l))
    have hj := abs_add_le (u.f b-u.f a) (u.f a-l)
    rw [show r-u.f b+(u.f b-u.f a+(u.f a-l))=r-l by ring,hjump] at hi
    linarith only [hi,hj,ha'',hb'']
  have hab : a<b := by
    by_contra! h
    have he : a=b := le_antisymm (ha.2.trans hb.1) h
    rw [he,sub_self,abs_zero] at hdis
    linarith only [hdis,hJ]
  have hlen : b-a≤2*w := by linarith only [ha.1,hb.2]
  let E := ∫ x in (c-w)..(c+w), (u.d x)^2
  have hE0 : 0≤E := intervalIntegral.integral_nonneg_of_forall
    (hca.le.trans hcb.le) (fun x => sq_nonneg (u.d x))
  have hi : (∫ x in a..b, (u.d x)^2)≤E := by
    exact intervalIntegral.integral_mono_interval ha.1 hab.le hb.2
      (Filter.Eventually.of_forall (fun x => sq_nonneg (u.d x)))
      u.sq_int
  have hsq1 : (J/2)^2≤(u.f b-u.f a)^2 := by
    rw [← sq_abs (u.f b-u.f a)]
    gcongr
  have hsq2 := (hsq1.trans ((u.restrict (hca.le.trans hcb.le) ha.1 hab.le hb.2).displacement_sq_le hab)).trans
    ((mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab.le)).trans
      (mul_le_mul_of_nonneg_right hlen hE0))
  have heps₀ : 0<ε := by rw [hε]; positivity
  change _ ≤ E
  apply (div_le_iff₀ (by positivity : 0<128*ε)).mpr
  rw [hε]
  nlinarith only [mul_le_mul_of_nonneg_left hsq2 hJ.le]

theorem jump_bridge_energy {c w J ε l r : ℝ} (hw : 0<w) (hJ : 0<J)
    (hε : ε=w*J/16) (hsmall : w≤J/16) (hjump : |r-l|=J)
    (u : Piece) {gL gR : ℝ→ℝ} (hL : Continuous gL) (hR : Continuous gR)
    (hsL : ∀ x∈Icc (c-w) c, |gL x-l|≤2*|x-c|)
    (hsR : ∀ x∈Icc c (c+w), |gR x-r|≤2*|x-c|)
    (hclose : (∫ x in (c-w)..c, |u.f x-gL x|) + (∫ x in c..(c+w), |u.f x-gR x|) ≤ ε) :
    J^3/(128*ε) ≤ ∫ x in (c-w)..(c+w), (u.d x)^2 :=
  jump_bridge_energy_weak hw hJ hε hsmall hjump (u.segment (c-w) (c+w)) hL hR hsL hsR hclose

#print axioms displacement_sq_le
#print axioms SegmentFit.displacement_sq_le
#print axioms jump_bridge_energy_weak
#print axioms jump_bridge_energy

end MumfordShah
