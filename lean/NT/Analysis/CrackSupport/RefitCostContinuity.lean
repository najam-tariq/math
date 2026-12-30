import NT.Analysis.CrackSupport.BaseDatumRefit

open Set Filter MeasureTheory
open scoped Topology Interval

namespace MumfordShah
noncomputable section

private theorem continuousAt_integral_unit_of_joint {F : (ℝ × ℝ) × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (hF : ContinuousOn F (S ×ˢ (univ : Set ℝ))) {p : ℝ × ℝ} (hp : p ∈ S) :
    ContinuousAt (fun q => ∫ t in (0:ℝ)..1, F (q,t)) p := by
  obtain ⟨δ,hδ,hB⟩ := Metric.isOpen_iff.mp hS p hp
  let K := Metric.closedBall p (δ/2)
  have hK : K ⊆ S := (Metric.closedBall_subset_ball (by linarith only [hδ])).trans hB
  have hKC : IsCompact (K ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : K ×ˢ Icc (0:ℝ) 1 ⊆ S ×ˢ (univ : Set ℝ) := fun _ hx => ⟨hK hx.1,mem_univ _⟩
  obtain ⟨B,hBd⟩ := hKC.exists_bound_of_continuousOn (hF.mono hsub)
  have hN : ∀ᶠ q in 𝓝 p, q ∈ K := Metric.closedBall_mem_nhds _ (by positivity)
  have hCont (q : ℝ × ℝ) (hq : q ∈ S) : Continuous (fun t : ℝ => F (q,t)) := by
    apply continuousOn_univ.mp
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨hq,ht⟩
  apply intervalIntegral.continuousAt_of_dominated_interval (F := fun q t => F (q,t))
    (x₀ := p) (μ := volume) (a := 0) (b := 1) (bound := fun _ => B)
  · exact hN.mono fun q hq => (hCont q (hK hq)).aestronglyMeasurable
  · apply hN.mono
    intro q hq
    apply ae_of_all
    intro t ht
    exact hBd (q,t) ⟨hq,Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)⟩
  · exact continuous_const.intervalIntegrable _ _
  · apply ae_of_all
    intro t _
    have hAt : ContinuousAt F (p,t) :=
      hF.continuousAt ((hS.prod isOpen_univ).mem_nhds (show (p,t) ∈ S ×ˢ (univ : Set ℝ) from ⟨hp,mem_univ _⟩))
    exact ContinuousAt.comp₂ (g := (id : ℝ × ℝ → ℝ × ℝ)) (h := fun _ => t)
      hAt continuousAt_id continuousAt_const

/-- At a nondegenerate pair of interval endpoints the actual fitted cost
is continuous even as the integration limits move. The proof rescales to
one fixed compact interval. -/
theorem neumann_bulk_continuousOn {μ : ℝ} (hμ : 0<μ) {G : ℝ → ℝ} (hG : Continuous G) :
    ContinuousOn (fun ab : ℝ × ℝ => bulk μ ab.1 ab.2 G (neumannRefit μ ab.1 ab.2 G hG)) refitOrdered := by
  let x (p : (ℝ × ℝ) × ℝ) := (p.1.2-p.1.1)*p.2+p.1.1
  let F (p : (ℝ × ℝ) × ℝ) :=
    let u := neumannRefit μ p.1.1 p.1.2 G hG
    (u.d (x p))^2+μ^2*(u.f (x p)-G (x p))^2
  have hx : Continuous x := by dsimp only [x]; fun_prop
  have hT : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1, x p)) := continuous_fst.prodMk hx
  have hMaps : MapsTo (fun p : (ℝ × ℝ) × ℝ => (p.1,x p))
      (refitOrdered ×ˢ (univ : Set ℝ)) (refitOrdered ×ˢ (univ : Set ℝ)) :=
    fun _ hp => ⟨hp.1,mem_univ _⟩
  have hd := (neumannRefit_slope_continuousOn hμ hG).comp hT.continuousOn hMaps
  have hf := (neumannRefit_value_continuousOn hμ hG).comp hT.continuousOn hMaps
  have hF : ContinuousOn F (refitOrdered ×ˢ (univ : Set ℝ)) :=
    (hd.pow 2).add (continuousOn_const.mul ((hf.sub (hG.comp hx).continuousOn).pow 2))
  have he (ab : ℝ × ℝ) : (ab.2-ab.1)*(∫ t in (0:ℝ)..1, F (ab,t)) =
      bulk μ ab.1 ab.2 G (neumannRefit μ ab.1 ab.2 G hG) := by
    let u := neumannRefit μ ab.1 ab.2 G hG
    have h := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
      (fun t => (u.d t)^2 + μ^2*(u.f t-G t)^2) (ab.2-ab.1) ab.1
    simpa only [F,x,u,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,bulk] using h
  intro ab hab
  have hI := continuousAt_integral_unit_of_joint refitOrdered_open hF hab
  have hDiff : Continuous (fun p : ℝ × ℝ => p.2-p.1) := continuous_snd.sub continuous_fst
  have hC := (hDiff.continuousAt (x := ab)).mul hI
  exact (hC.congr_of_eventuallyEq (Eventually.of_forall fun p => (he p).symm)).continuousWithinAt

/-- The unperturbed fitted interval cost is now continuous also at the
collisions used when compactifying an ordered list of cuts. -/
theorem baseIntervalCost_continuous {μ : ℝ} (hμ : 0<μ) : Continuous (baseIntervalCost μ) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,b⟩
  rcases lt_trichotomy a b with hlt|heq|hgt
  · have hp : (a,b) ∈ refitOrdered := hlt
    have hc := ((neumann_bulk_continuousOn hμ baseDatum_continuous_refit) (a,b) hp).continuousAt
      (refitOrdered_open.mem_nhds hp)
    apply hc.congr_of_eventuallyEq
    have hn : ∀ᶠ q in 𝓝 (a,b), q ∈ refitOrdered := refitOrdered_open.mem_nhds hp
    filter_upwards [hn] with q hq
    exact if_pos hq
  · subst b
    exact baseIntervalCost_continuousAt_collision hμ a
  · have hn : ∀ᶠ q : ℝ × ℝ in 𝓝 (a,b), q.2 < q.1 :=
      (isOpen_lt continuous_snd continuous_fst).mem_nhds hgt
    have hc : ContinuousAt (fun _ : ℝ × ℝ => (0:ℝ)) (a,b) := continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    exact if_neg (not_lt_of_ge hq.le)

#print axioms neumann_bulk_continuousOn
#print axioms baseIntervalCost_continuous

end
end MumfordShah
