import NT.RandomGraphs.Analyticity.Feedback

namespace BJR
open Set Filter
open scoped Topology ContDiff
noncomputable section

def hub (c : ℝ) : ℝ := survival c none

def hubGap (p : ℝ × ℝ) : ℝ := hazard p.2 - p.1*(8*p.2+leafFeedback p)

theorem hubGap_smooth {p : ℝ × ℝ} (hp : p∈domain) :
    ContDiffAt ℝ 2 hubGap p := by
  have h := (feedback_smooth p hp).contDiffAt (domain_open.mem_nhds hp)
  have hh : ContDiffAt ℝ 2 hazard p.2 := hazard_smooth hp.2.2
  have hhs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => hazard q.2) p :=
    hh.comp (g := hazard) (f := (Prod.snd : ℝ × ℝ → ℝ)) p contDiffAt_snd
  unfold hubGap
  fun_prop

theorem hubGap_hasDerivAt_u {c u : ℝ} (hp : (c,u)∈domain) :
    HasDerivAt (fun v => hubGap (c,v)) (hazard₁ u-c*(8+feedbackU (c,u))) u := by
  have hp' : HasDerivAt (fun t : ℝ => (c,t)) (0,1) u :=
    (hasDerivAt_const u c).prodMk (hasDerivAt_id u)
  have hf := (feedback_hasFDerivAt hp).comp_hasDerivAt u hp'
  have hF : HasDerivAt (fun v => leafFeedback (c,v)) (feedbackU (c,u)) u := by simpa using hf
  have h := (hazard_deriv hp.2.2).sub
    ((((hasDerivAt_id u).const_mul 8).add hF).const_mul c)
  simpa [hubGap,Pi.add_apply,Pi.sub_apply] using h

theorem hubGap_u_pos {c u : ℝ} (hp : (c,u)∈domain) (hu : 19/20<u) :
    0<hazard₁ u-c*(8+feedbackU (c,u)) := by
  have hf := feedbackU_bounds hp
  have h20 : (20:ℝ) ≤ hazard₁ u := by
    have he := inv_anti₀ (show 0<1-u from sub_pos.mpr hp.2.2)
      (show 1-u≤1/20 by linarith)
    simpa [hazard₁] using he
  have hR := mul_le_mul (show c≤5/4 from hp.1.2.le)
    (show 8+feedbackU (c,u)≤9 by linarith only [hf.2])
    (show 0≤8+feedbackU (c,u) by linarith only [hf.1]) (by norm_num)
  linarith only [h20,hR]

theorem hubGap_strictMono {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    StrictMonoOn (fun u => hubGap (c,u)) (Ioo (19/20:ℝ) 1) := by
  have aux (u : ℝ) (hu : u∈Ioo (19/20:ℝ) 1) : (c,u)∈domain :=
    ⟨hc,⟨by linarith [hu.1],hu.2⟩⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun u hu => (hubGap_hasDerivAt_u (aux u hu)).continuousAt.continuousWithinAt)
  intro u hu
  have hI := (interior_subset hu : u∈Ioo (19/20:ℝ) 1)
  rw [(hubGap_hasDerivAt_u (aux u hI)).deriv]
  exact hubGap_u_pos (aux u hI) hI.1

theorem hub_mem {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    hub c ∈ Ioo (19/20:ℝ) 1 :=
  ⟨survival_hub_high hc.1.le, survival_lt_one (by linarith [hc.1]) none⟩

theorem hubGap_zero {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) : hubGap (c,hub c)=0 :=
  sub_eq_zero.mpr (feedback_equation hc)

theorem hub_smooth {c : ℝ} (hc : c∈Ioo (3/4:ℝ) (5/4)) :
    ContDiffAt ℝ 2 hub c := by
  have hP : (c,hub c)∈domain := params_domain hc
  have hH := hub_mem hc
  obtain ⟨g,hg,hSmooth,hEq⟩ :=
    scalar_implicit (by norm_num) (hubGap_smooth hP) (hubGap_hasDerivAt_u hP)
      (hubGap_u_pos hP hH.1).ne'
  have hI : ∀ᶠ d in 𝓝 c, g d∈Ioo (19/20:ℝ) 1 := by
    apply hSmooth.continuousAt
    rw [hg]
    exact Ioo_mem_nhds hH.1 hH.2
  have hEv : g =ᶠ[𝓝 c] hub := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2,hI,hEq] with d hd hG he
    exact (hubGap_strictMono hd).injOn hG (hub_mem hd)
      (he.trans ((hubGap_zero hc).trans (hubGap_zero hd).symm))
  exact hSmooth.congr_of_eventuallyEq hEv.symm

#print axioms hub_smooth
end
end BJR
