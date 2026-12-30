import Witness.LanfordInheritedReferenceTip
import Witness.LanfordActualRawShell

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem eventually_nonzero_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) (ha : a≠0) : ∀ᶠ n in atTop, f n≠0 := by
  rcases lt_or_gt_of_ne ha with hN | hP
  · exact (h.eventually (gt_mem_nhds hN)).mono (fun _ hx => hx.ne)
  · exact (h.eventually (lt_mem_nhds hP)).mono (fun _ hx => hx.ne')

/-- The exact raw four-iterate equation is uniform across an endpoint
zero. At a nonzero limiting endpoint use the nested moving limits;
at a zero use the actual maps' uniform tip bound instead. -/
theorem OldParamMovingLimit.eventually_raw_four_eq_inherited
    {I : Set ℝ} {Fs : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {L M : ℝ}
    (h : OldParamMovingLimit I Fs G) (hI : IsCompact I)
    (hCtl : ∀ᶠ n in atTop, ∀ s∈I, OldTipControl (Fs n s) L M)
    (hRef : ∀ s∈I, G s 1≠0 →
      G s 1∈Ioo (-1:ℝ) 1 ∧ G s (G s 1)∈Ioo (0:ℝ) 1 ∧ G s (G s (G s 1))≠0) :
    ∀ᶠ n in atTop, ∀ s∈I, (((Fs n s)^[4]) 0=0 ↔ Fs n s 1=0) := by
  by_contra hBad
  have hf : ∃ᶠ n in atTop, ∃ s ∈ I, ¬ (((Fs n s)^[4]) 0=0 ↔ Fs n s 1=0) :=
    (Filter.not_eventually.mp hBad).mono (fun _ hn => by
      push Not at hn
      obtain ⟨x,hx,hh⟩ := hn
      exact ⟨x,hx,by tauto⟩)
  obtain ⟨ns,hns,hw⟩ := extraction_of_frequently_atTop hf
  choose ss hss hb using hw
  obtain ⟨s,hs,ks,hks,hT⟩ := hI.tendsto_subseq hss
  let f := fun j => Fs (ns (ks j)) (ss (ks j))
  have ht : Tendsto (ss ∘ ks) atTop (𝓝[I] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall (fun j => hss (ks j))⟩
  have hn := hns.tendsto_atTop.comp hks.tendsto_atTop
  have hc : ∀ᶠ j in atTop, OldTipControl (f j) L M :=
    (hn.eventually hCtl).mono (fun j hj => hj _ (hss (ks j)))
  have hA : Tendsto (fun j => f j 1) atTop (𝓝 (G s 1)) :=
    h s hs 1 (by norm_num) one_ne_zero (ns ∘ ks) (ss ∘ ks) (fun _ => 1)
      hn ht (tendsto_const_nhdsWithin (by norm_num))
  by_cases hz : G s 1=0
  · rw [hz] at hA
    have hE := hA.abs
    rw [abs_zero] at hE
    have hQ := (hA.pow 2).const_mul M
    rw [zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hQ
    have hP := hE.const_mul (L*M)
    rw [mul_zero] at hP
    have hGood : ∀ᶠ j in atTop, ((f j)^[4]) 0=0 ↔ f j 1=0 := by
      filter_upwards [hc,hE.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
        hQ.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2)),
        hP.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with j hj h₁ h₂ h₃
      exact hj.raw_four_zero_iff h₁.le h₂.le h₃
    obtain ⟨j,hj⟩ := hGood.exists
    exact hb (ks j) hj
  · obtain ⟨ha,hb',hnz⟩ := hRef s hs hz
    have hAI : Tendsto (fun j => f j 1) atTop (𝓝[Icc (-1:ℝ) 1] (G s 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hA,
        (hA.eventually (Ioo_mem_nhds ha.1 ha.2)).mono (fun _ hj => Ioo_subset_Icc_self hj)⟩
    have hB : Tendsto (fun j => f j (f j 1)) atTop (𝓝 (G s (G s 1))) :=
      h s hs _ (Ioo_subset_Icc_self ha) hz (ns ∘ ks) (ss ∘ ks) _ hn ht hAI
    have hBI : Tendsto (fun j => f j (f j 1)) atTop (𝓝[Icc (-1:ℝ) 1] (G s (G s 1))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hB,
        (hB.eventually (Ioo_mem_nhds hb'.1 hb'.2)).mono (fun _ hj =>
          ⟨(by norm_num : (-1:ℝ)≤0).trans hj.1.le,hj.2.le⟩)⟩
    have hV : Tendsto (fun j => f j (f j (f j 1))) atTop (𝓝 (G s (G s (G s 1)))) :=
      h s hs _ ⟨(by norm_num : (-1:ℝ)≤0).trans hb'.1.le,hb'.2.le⟩ hb'.1.ne'
        (ns ∘ ks) (ss ∘ ks) _ hn ht hBI
    have hGood : ∀ᶠ j in atTop, ((f j)^[4]) 0=0 ↔ f j 1=0 := by
      filter_upwards [hc,eventually_nonzero_of_tendsto hA hz,eventually_nonzero_of_tendsto hV hnz]
        with j hj h1 h4
      rw [raw_four_eq_at_one hj.tip]
      exact ⟨fun h => (h4 h).elim,fun h => (h1 h).elim⟩
    obtain ⟨j,hj⟩ := hGood.exists
    exact hb (ks j) hj

/-- Transfer the normalized equations without dividing by the
vanishing next scale. -/
theorem raw_doubled_eq_inherited_of_prefix {G : ℝ → ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hn : 0<n) (hPre : ∀ j<n, finiteNormalizedTimeReturn G j t 1<0)
    (hR : (((finiteNormalizedTimeReturn G n t)^[4]) 0=0 ↔ finiteNormalizedTimeReturn G n t 1=0)) :
    IsPeriodicPt (G t) (2^(n+2)) 0 ↔ IsPeriodicPt (G t) (2^(n+1)) 0 := by
  have ⟨h0,hS⟩ := raw_scale_ne_zero_of_finite_prefix hn (fun j hj => (hPre j hj).ne)
  let F := finiteNormalizedTimeReturn G n t
  have hTip : F 0=1 := finite_return_tip_of_negative_prefix hn hPre
  have hTwoEq : (F^[2]) 0=F 1 := by
    simp only [show (2:ℕ)=1+1 from rfl,iterate_succ_apply',iterate_zero_apply,hTip]
  have hFour := finite_return_raw_iterate_zero_iff h0 hS 4
  have hTwo := finite_return_raw_iterate_zero_iff h0 hS 2
  change (F^[4]) 0=0 ↔ F 1=0 at hR
  have h4 : (2:ℕ)^n*4=2^(n+2) := (pow_add (2:ℕ) n 2).symm
  have h2 : (2:ℕ)^n*2=2^(n+1) := (pow_succ (2:ℕ) n).symm
  rw [←hTwoEq,hFour,hTwo,h4,h2] at hR
  exact hR

/-- The entire extended inherited strip admits only the inherited
zeros of the raw doubled return in the same matched analytic family. -/
theorem LanfordCertifiedPhaseGraph.actual_inherited_edge {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hNewton : lanfordWeightedNewton p=p)
    {G : ℝ → ℝ → ℝ} {c β C : ℝ} (hc : c < 0) (hβ : 0<β)
    (hLocal : ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
      ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
      ∀ y∈Icc (-1:ℝ) 1, |finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n) y-
        lanfordRealCoeffMap (g.Γ x) y| ≤ ε)
    (hPrefix : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ j ≤ n,
      finiteNormalizedTimeReturn G j (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0)
    (hLocalCtl : ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      OldTipControl (finiteNormalizedTimeReturn G n (τ*((Real.sqrt g.lam)⁻¹)^n)) C C)
    {d : ℝ} (hd : |d|=1) :
    ∀ᶠ n : ℕ in atTop, ∀ s∈lanfordExtendedCrossing,
      let t := d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^n
      IsPeriodicPt (G t) (2^(n+34)) (0:ℝ) ↔ IsPeriodicPt (G t) (2^(n+33)) (0:ℝ) := by
  have hI : IsCompact lanfordExtendedCrossing := isCompact_Icc
  have hSub : lanfordExtendedCrossing ⊆ Ioc (0:ℝ) (5/12) :=
    fun s hs => ⟨(by norm_num : (0:ℝ)<2057/5000).trans_le hs.1,hs.2⟩
  obtain ⟨hMov,hPre,hCtl⟩ := g.actual_moving_itinerary_with_tip (N:=32) hp hNewton
    hI hSub hc hβ hLocal hPrefix (g.extended_reference_windows hp hNewton) d hd
  obtain ⟨L,M,hCtl⟩ := hCtl C hLocalCtl
  have hR := (hMov 32 le_rfl).eventually_raw_four_eq_inherited hI hCtl
    (g.inherited_reference_nonzero hp hNewton)
  filter_upwards [hR,hPre] with n hRaw hn s hs
  exact raw_doubled_eq_inherited_of_prefix (by omega : 0<n+32) (hn s hs) (hRaw s hs)

#print axioms OldParamMovingLimit.eventually_raw_four_eq_inherited
#print axioms raw_doubled_eq_inherited_of_prefix
#print axioms LanfordCertifiedPhaseGraph.actual_inherited_edge

end
end FeigenbaumTangency
