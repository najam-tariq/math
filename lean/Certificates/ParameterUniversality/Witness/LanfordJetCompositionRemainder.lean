import Witness.LanfordUniformTimeJet

namespace FeigenbaumTangency
open Set Function
noncomputable section

private theorem smooth_slice {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H) (t : ℝ) :
    ContDiff ℝ shapeSmoothOrder (fun x => H (t,x)) :=
  hH.comp (contDiff_const.prodMk contDiff_id)

theorem FiniteJetBound.weaken {m n : ℕ} {f : ℝ→ℝ} {I : Set ℝ} {A B : ℝ}
    (h : FiniteJetBound n f I A) (hm : m≤n) (hA : A≤B) :
    FiniteJetBound m f I B :=
  fun j hj x hx => (h j (hj.trans hm) x hx).trans hA

private theorem hasDerivAt_space_jet_slice {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    (j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv j (fun y => H (s,y)) x)
      (iteratedDeriv j (fun y => planePartial timeDirection H (t,y)) x) t := by
  have ha : ContDiff ℝ shapeSmoothOrder (fun s => iteratedDeriv j (fun y => H (s,y)) x) := by
    simp_rw [spaceSlice_iteratedDeriv_eq_planePartial hH j]
    exact (iter_planePartial_smooth hH _ j).comp (contDiff_id.prodMk contDiff_const)
  have he := mixed_iteratedDeriv_time_space hH 1 j t x
  simp_rw [iteratedDeriv_one] at he
  have he' (y : ℝ) : deriv (fun s => H (s,y)) t=planePartial timeDirection H (t,y) := by
    simpa only [iteratedDeriv_one,Function.iterate_one] using
      timeSlice_iteratedDeriv_eq_planePartial hH 1 t y
  simp_rw [he'] at he
  have h := (ha.differentiable (by simp [shapeSmoothOrder]) t).hasDerivAt
  rwa [he] at h

/-- Integrate a uniform bound on the time derivative of every spatial jet. -/
theorem finiteJet_time_difference {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    {n : ℕ} {I : Set ℝ} {r M : ℝ} (hr : 0≤r)
    (hM : ∀ t∈Icc (0:ℝ) r, FiniteJetBound n (fun x => planePartial timeDirection H (t,x)) I M) :
    FiniteJetBound n ((fun x => H (r,x))-(fun x => H (0,x))) I (M*r) := by
  intro j hj x hx
  have hs : ∀ t∈Icc (0:ℝ) r, HasDerivWithinAt (fun s => iteratedDeriv j (fun y => H (s,y)) x)
      (iteratedDeriv j (fun y => planePartial timeDirection H (t,y)) x) (Icc 0 r) t :=
    fun t _ => (hasDerivAt_space_jet_slice hH j t x).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hs
    (fun t ht => by simpa only [Real.norm_eq_abs] using hM t (Ico_subset_Icc_self ht) j hj x hx)
    r ⟨hr,le_rfl⟩
  have hj' : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_sub ((smooth_slice hH r).of_le hj').contDiffAt
    ((smooth_slice hH 0).of_le hj').contDiffAt]
  simpa only [Real.norm_eq_abs,sub_zero] using h

/-- Taylor's first-order error with a uniform second derivative bound on the
spatial jets. Using the whole interval bound costs at most a factor of two
relative to the integral remainder. -/
theorem finiteJet_time_linear_remainder {H : ℝ×ℝ→ℝ} (hH : ContDiff ℝ shapeSmoothOrder H)
    {n : ℕ} {I : Set ℝ} {r M : ℝ} (hr : 0≤r) (hM0 : 0≤M)
    (hM : ∀ t∈Icc (0:ℝ) r,
      FiniteJetBound n (fun x => planePartial timeDirection (planePartial timeDirection H) (t,x)) I M) :
    FiniteJetBound n (fun x => H (r,x)-H (0,x)-r*planePartial timeDirection H (0,x)) I (M*r^2) := by
  let D := planePartial timeDirection H
  have hD := planePartial_smooth hH timeDirection
  have hClose (t : ℝ) (ht : t∈Icc (0:ℝ) r) :
      FiniteJetBound n ((fun x => D (t,x))-(fun x => D (0,x))) I (M*r) := by
    have h := finiteJet_time_difference hD ht.1
      (fun s hs => hM s ⟨hs.1,hs.2.trans ht.2⟩)
    exact h.weaken le_rfl (mul_le_mul_of_nonneg_left ht.2 hM0)
  intro j hj x hx
  let S := fun t => iteratedDeriv j (fun y => H (t,y)) x
  let d := fun t => iteratedDeriv j (fun y => D (t,y)) x
  have hDiff (t : ℝ) :
      HasDerivAt (fun s => S s-s*d 0) (d t-d 0) t := by
    simpa only [id_eq,one_mul] using
      (hasDerivAt_space_jet_slice hH j t x).sub ((hasDerivAt_id t).mul_const (d 0))
  have hj' : (j:WithTop ℕ∞) ≤ shapeSmoothOrder := WithTop.coe_le_coe.mpr le_top
  have hb (t : ℝ) (ht : t∈Ico (0:ℝ) r) : ‖d t-d 0‖≤ M*r := by
    have h := hClose t (Ico_subset_Icc_self ht) j hj x hx
    rw [iteratedDeriv_sub ((smooth_slice hD t).of_le hj').contDiffAt
      ((smooth_slice hD 0).of_le hj').contDiffAt] at h
    exact (Real.norm_eq_abs _).trans_le h
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hDiff t).hasDerivWithinAt) hb r ⟨hr,le_rfl⟩
  have hHs : ContDiff ℝ shapeSmoothOrder ((fun x => H (r,x))-(fun x => H (0,x))) :=
    (smooth_slice hH r).sub (smooth_slice hH 0)
  have hCs : ContDiff ℝ shapeSmoothOrder (fun x => r*D (0,x)) := contDiff_const.mul (smooth_slice hD 0)
  change |iteratedDeriv j
    (((fun x => H (r,x))-(fun x => H (0,x)))-(fun x => r*D (0,x))) x|≤_
  rw [iteratedDeriv_sub (hHs.of_le hj').contDiffAt (hCs.of_le hj').contDiffAt,
    iteratedDeriv_sub ((smooth_slice hH r).of_le hj').contDiffAt
      ((smooth_slice hH 0).of_le hj').contDiffAt,iteratedDeriv_const_mul_field]
  change |S r-S 0-r*d 0|≤M*r^2
  have he : S r-S 0-r*d 0=(S r-r*d 0)-(S 0-0*d 0) := by ring
  rw [he,←Real.norm_eq_abs]
  exact h.trans_eq (by ring)

private def betweenMaps (g k : ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  (1-z.1)*g z.2+z.1*k z.2

private theorem betweenMaps_smooth {g k : ℝ→ℝ} (hg : ContDiff ℝ shapeSmoothOrder g)
    (hk : ContDiff ℝ shapeSmoothOrder k) : ContDiff ℝ shapeSmoothOrder (betweenMaps g k) :=
  ((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
    (contDiff_fst.mul (hk.comp contDiff_snd))

private theorem betweenMaps_maps {g k : ℝ→ℝ} {I J : Set ℝ}
    (hJ : Convex ℝ J) (hgm : MapsTo g I J) (hkm : MapsTo k I J)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    MapsTo (fun x => betweenMaps g k (t,x)) I J := by
  intro x hx
  exact hJ (hgm hx) (hkm hx) (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem betweenMaps_jet {g k : ℝ→ℝ} {I : Set ℝ} {n : ℕ} {D : ℝ}
    (hg : ContDiff ℝ shapeSmoothOrder g) (hk : ContDiff ℝ shapeSmoothOrder k)
    (hgj : FiniteJetBound n g I D) (hkj : FiniteJetBound n k I D)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    FiniteJetBound n (fun x => betweenMaps g k (t,x)) I D := by
  have h := (FiniteJetBound.add (contDiff_const.mul hg) (contDiff_const.mul hk)
    (hgj.const_mul_real (1-t)) (hkj.const_mul_real t))
  have he : |1-t| * D+|t| * D=D := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]; ring
  rwa [he] at h

private theorem betweenMaps_hasDerivAt (g k : ℝ→ℝ) (t x : ℝ) :
    HasDerivAt (fun s => betweenMaps g k (s,x)) (k x-g x) t := by
  have h₀ := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const (g x)
  have h₁ := (hasDerivAt_id t).mul_const (k x)
  simpa only [betweenMaps,id_eq,zero_sub,neg_mul,one_mul,neg_add_eq_sub] using h₀.add h₁

private theorem composed_betweenMaps_partial {f g k : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hk : ContDiff ℝ shapeSmoothOrder k) (t x : ℝ) :
    planePartial timeDirection (f ∘ betweenMaps g k) (t,x) =
      deriv f (betweenMaps g k (t,x))*(k x-g x) := by
  have hAff := betweenMaps_hasDerivAt g k t x
  have hMove := ((hf.differentiable (by simp [shapeSmoothOrder]) _).hasDerivAt.comp t hAff)
  have hS := timeSlice_iteratedDeriv_eq_planePartial (hf.comp (betweenMaps_smooth hg hk)) 1 t x
  rw [iteratedDeriv_one,iterate_one] at hS
  exact hS.symm.trans hMove.deriv

private theorem composed_betweenMaps_second {f g k : ℝ→ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hk : ContDiff ℝ shapeSmoothOrder k) (t x : ℝ) :
    planePartial timeDirection (planePartial timeDirection (f ∘ betweenMaps g k)) (t,x) =
      deriv (deriv f) (betweenMaps g k (t,x))*(k x-g x)*(k x-g x) := by
  let H := f ∘ betweenMaps g k
  have hH : ContDiff ℝ shapeSmoothOrder H := hf.comp (betweenMaps_smooth hg hk)
  have hTime := timeSlice_iteratedDeriv_eq_planePartial (planePartial_smooth hH timeDirection) 1 t x
  rw [iteratedDeriv_one,iterate_one] at hTime
  have hEq : (fun s => planePartial timeDirection H (s,x)) =
      fun s => deriv f (betweenMaps g k (s,x))*(k x-g x) :=
    funext fun s => composed_betweenMaps_partial hf hg hk s x
  rw [←hTime,hEq]
  have hd := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp [shapeSmoothOrder])
  exact (((hd _).hasDerivAt.comp t (betweenMaps_hasDerivAt g k t x)).mul_const (k x-g x)).deriv

/-- The composition difference costs just one additional jet of the outer
function. The inner arguments need not stay inside any larger domain. -/
theorem finiteJet_comp_difference {f g k : ℝ→ℝ} {n : ℕ} {I J : Set ℝ} {C D E : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hk : ContDiff ℝ shapeSmoothOrder k)
    (hJ : Convex ℝ J) (hgm : MapsTo g I J) (hkm : MapsTo k I J)
    (hC : 0≤C) (hD : 1≤D) (hE : 0≤E)
    (hf' : FiniteJetBound n (deriv f) J C)
    (hgj : FiniteJetBound n g I D) (hkj : FiniteJetBound n k I D)
    (hd : FiniteJetBound n (k-g) I E) :
    FiniteJetBound n ((f ∘ k)-(f ∘ g)) I ((2:ℝ)^n*((n.factorial:ℝ)*D^n*C)*E) := by
  let H := f ∘ betweenMaps g k
  have hB := betweenMaps_smooth hg hk
  have hH : ContDiff ℝ shapeSmoothOrder H := hf.comp hB
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hT (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      FiniteJetBound n (fun x => planePartial timeDirection H (t,x)) I
        ((2:ℝ)^n*((n.factorial:ℝ)*D^n*C)*E) := by
    have hs := smooth_slice hB t
    have hcomp := FiniteJetBound.comp_fixed hfd hs (betweenMaps_maps hJ hgm hkm ht) hC hD hf'
      (betweenMaps_jet hg hk hgj hkj ht)
    have h := FiniteJetBound.mul (hfd.comp hs) (hk.sub hg)
      (by positivity : 0≤(n.factorial:ℝ)*D^n*C) hE hcomp hd
    simpa only [H,composed_betweenMaps_partial hf hg hk] using h
  have h := finiteJet_time_difference hH (by norm_num : (0:ℝ)≤1) hT
  have h₀ : (fun x => H (0,x))=f ∘ g := by funext x; simp [H,betweenMaps]
  have h₁ : (fun x => H (1,x))=f ∘ k := by funext x; simp [H,betweenMaps]
  simpa only [h₀,h₁,mul_one] using h

/-- Second-order composition error in the inner function. The only
higher derivatives enter through the fixed outer map. -/
theorem finiteJet_comp_linear_remainder {f g k : ℝ→ℝ} {n : ℕ} {I J : Set ℝ} {C D E : ℝ}
    (hf : ContDiff ℝ shapeSmoothOrder f) (hg : ContDiff ℝ shapeSmoothOrder g)
    (hk : ContDiff ℝ shapeSmoothOrder k)
    (hJ : Convex ℝ J) (hgm : MapsTo g I J) (hkm : MapsTo k I J)
    (hC : 0≤C) (hD : 1≤D) (hE : 0≤E)
    (hf'' : FiniteJetBound n (deriv (deriv f)) J C)
    (hgj : FiniteJetBound n g I D) (hkj : FiniteJetBound n k I D)
    (hd : FiniteJetBound n (k-g) I E) :
    FiniteJetBound n (fun x => f (k x)-f (g x)-deriv f (g x)*(k x-g x)) I
      (((2:ℝ)^n)^2*((n.factorial:ℝ)*D^n*C)*E^2) := by
  let H := f ∘ betweenMaps g k
  have hB := betweenMaps_smooth hg hk
  have hH : ContDiff ℝ shapeSmoothOrder H := hf.comp hB
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hfd' := (contDiff_infty_iff_deriv.mp hfd).2
  let Q := (n.factorial:ℝ)*D^n*C
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hT (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      FiniteJetBound n (fun x => planePartial timeDirection (planePartial timeDirection H) (t,x)) I
        (((2:ℝ)^n)^2*Q*E^2) := by
    have hs := smooth_slice hB t
    have hcomp := FiniteJetBound.comp_fixed hfd' hs (betweenMaps_maps hJ hgm hkm ht) hC hD hf''
      (betweenMaps_jet hg hk hgj hkj ht)
    have hM := FiniteJetBound.mul (hfd'.comp hs) (hk.sub hg) hQ hE hcomp hd
    have hN := FiniteJetBound.mul ((hfd'.comp hs).mul (hk.sub hg)) (hk.sub hg)
      (by positivity : 0≤(2:ℝ)^n*Q*E) hE hM hd
    have hEq : (2:ℝ)^n*((2:ℝ)^n*Q*E)*E=((2:ℝ)^n)^2*Q*E^2 := by ring
    simpa only [H,composed_betweenMaps_second hf hg hk,Pi.sub_apply,hEq] using hN
  have h := finiteJet_time_linear_remainder hH (by norm_num : (0:ℝ)≤1)
    (by positivity : 0≤((2:ℝ)^n)^2*Q*E^2) hT
  simpa only [H,composed_betweenMaps_partial hf hg hk,betweenMaps,sub_self,zero_mul,one_mul,sub_zero,
    zero_add,add_zero,one_pow,mul_one,Function.comp_apply] using h

#print axioms finiteJet_time_difference
#print axioms finiteJet_time_linear_remainder
#print axioms finiteJet_comp_difference
#print axioms finiteJet_comp_linear_remainder
end
end FeigenbaumTangency
