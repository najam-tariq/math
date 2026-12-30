import Witness.DaughterFromCenter

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X : ℝ→ℝ} {a b c d p : ℝ} {k : ℕ}

def critRead (f : ℝ→ℝ) (c : ℝ) (k : ℕ) (t : ℝ) := physicalCycleReturn f k (t,c)

theorem critRead_continuous (hf : ContDiff ℝ shapeSmoothOrder f) (c : ℝ) (k : ℕ) :
    Continuous (critRead f c k) :=
  (physicalCycleReturn_smooth hf k).continuous.comp (continuous_id.prodMk continuous_const)

theorem constant_side {I : Set ℝ} {u v : ℝ} (hI : IsPreconnected I) (hX : ContinuousOn X I)
    (h : ∀ t∈I, X t≠c) (hu : u∈I) (hv : v∈I) : X u<c ↔ X v<c := by
  have aux (s t : ℝ) (hs : s∈I) (ht : t∈I) (hlt : X s<c) : X t<c := by
    by_contra! hge
    obtain ⟨r,hr,he⟩ := hI.intermediate_value hs ht hX (show c∈Icc (X s) (X t) from ⟨hlt.le,hge⟩)
    exact h _ hr he
  exact ⟨aux _ _ hu hv,aux _ _ hv hu⟩

theorem center_shrink (h : AppendixAShape f c d) (hk : 0<k)
    (hp : IsPeriodicPt (fun z => p*f z) k c) :
    ∃ δ>0, ∀ q∈Metric.ball p δ, ∀ x∈Metric.ball c δ,
      |physicalCycleReturn f k (q,x)-critRead f c k q|≤(1:ℝ)/2*|x-c| := by
  have h0 : cycleSlope f k (p,c)=0 := (h.superstable_center hk hp).1.deriv
  have hsmall : ∀ᶠ z in 𝓝 ((p,c):ℝ×ℝ), |cycleSlope f k z|<(1:ℝ)/2 :=
    (cycleSlope_continuous h.smooth k).abs.continuousAt.tendsto.eventually
      (gt_mem_nhds (by rw [h0,abs_zero]; norm_num))
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨δ,hδ,?_⟩
  intro q hq x hx
  let g := fun y => q*f y
  have hg : Differentiable ℝ g :=
    (h.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul q
  have hd (y : ℝ) (hy : y∈Metric.ball c δ) : ‖deriv (g^[k]) y‖≤(1:ℝ)/2 := by
    have hin : (q,y)∈Metric.ball (p,c) δ := by
      rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt hq hy
    rw [Real.norm_eq_abs]
    exact (hnear hin).le
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hg.iterate k y)
    hd (convex_ball c δ) (Metric.mem_ball_self hδ) hx
  simpa only [Real.norm_eq_abs] using hh

/-- The first-new rule excludes zeros of both displacements. Near p the
critical return contracts, fixing the relative signs throughout (p,b). -/
theorem two_reads_same_side (h : AppendixAShape f c d) (hk : 0<k)
    (hp : IsPeriodicPt (fun z => p*f z) k c)
    (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    {q : ℝ} (hq : q∈Ioo p b) : critRead f c (k*2) q<c ↔ critRead f c k q<c := by
  let A := critRead f c k
  let B := critRead f c (k*2)
  have hA := critRead_continuous h.smooth c k
  have hB := critRead_continuous h.smooth c (k*2)
  have hnB (t : ℝ) (ht : t∈Ioo p b) : B t≠c := fun he => ht.2.not_ge (hfirst.2 ⟨ht.1,he⟩)
  have hnA (t : ℝ) (ht : t∈Ioo p b) : A t≠c := fun he =>
    hnB t ht ((show IsPeriodicPt (fun z => t*f z) k c from he).mul_const 2)
  obtain ⟨δ,hδ,hs⟩ := center_shrink h hk hp
  have hnear : ∀ᶠ t in 𝓝 p, A t∈Metric.ball c δ := by
    have hlim : Tendsto A (𝓝 p) (𝓝 c) := (show A p=c from hp) ▸ (show ContinuousAt A p from hA.continuousAt).tendsto
    exact hlim.eventually (Metric.ball_mem_nhds _ hδ)
  have htest : ∀ᶠ t in 𝓝[>] p, t∈Ioo p b ∧ t∈Metric.ball p δ ∧ A t∈Metric.ball c δ := by
    filter_upwards [Ioo_mem_nhdsGT (hq.1.trans hq.2),mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds p hδ),mem_nhdsWithin_of_mem_nhds hnear] with t ht hu hv
    exact ⟨ht,hu,hv⟩
  obtain ⟨t,ht,hu,hv⟩ := htest.exists
  have he : B t=physicalCycleReturn f k (t,A t) := by
    change ((fun z => t*f z)^[k*2]) c=_
    rw [iterate_mul]; rfl
  have hbound : |B t-A t|≤(1:ℝ)/2*|A t-c| := he.symm ▸ hs t hu _ hv
  rw [constant_side isPreconnected_Ioo hB.continuousOn hnB hq ht,
      constant_side isPreconnected_Ioo hA.continuousOn hnA hq ht]
  change B t<c ↔ A t<c
  rcases (hnA t ht).lt_or_gt with hl|hl
  · rw [abs_of_neg (sub_neg.mpr hl)] at hbound
    exact iff_of_true (by linarith only [(abs_le.mp hbound).2,hl]) hl
  · rw [abs_of_pos (sub_pos.mpr hl)] at hbound
    exact iff_of_false (by linarith only [(abs_le.mp hbound).1,hl]) hl.not_gt

/-- On the left of the doubled center the mark lies on the same side
of the peak as the half return of the peak at the center. -/
theorem DaughterArc.left_side (H : DaughterArc f k c p b a X)
    (h : AppendixAShape f c d) (hk : 0<k)
    (hp : IsPeriodicPt (fun z => p*f z) k c)
    (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    {q : ℝ} (hq : q∈Ioo a b) : X q<c ↔ critRead f c k b<c := by
  have hab := H.bounds.2
  have hb := right_mem_Ioc.mpr hab
  have hper := (H.arc.mark b hb).period
  rw [H.arc.center] at hper
  have hbper : IsPeriodicPt (fun z => b*f z) (k*2) c := by
    rw [←hper]; exact isPeriodicPt_minimalPeriod _ _
  have hnA (t : ℝ) (ht : t∈Ioc p b) : critRead f c k t≠c := by
    intro e
    have hshort : IsPeriodicPt (fun z => t*f z) k c := e
    have heq : t=b := ht.2.antisymm (hfirst.2 ⟨ht.1,hshort.mul_const 2⟩)
    subst t
    have hle := hshort.minimalPeriod_le hk
    omega
  have hnX (t : ℝ) (ht : t∈Ioo a b) : X t≠c := H.avoids _ ht 0
  obtain ⟨δ,hδ,hsmall⟩ := center_shrink h (by omega : 0<k*2) hbper
  have hnear : Tendsto X (𝓝[<] b) (𝓝 c) := by
    rw [←H.arc.center]
    apply (H.arc.cont b hb).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self))
  have ht : ∀ᶠ t in 𝓝[<] b, t∈Ioo a b ∧ t∈Metric.ball b δ ∧ X t∈Metric.ball c δ := by
    filter_upwards [Ioo_mem_nhdsLT hab,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ),
      hnear.eventually (Metric.ball_mem_nhds c hδ)] with t ht hu hv
    exact ⟨ht,hu,hv⟩
  obtain ⟨t,ht,hu,hv⟩ := ht.exists
  have hbd := hsmall t hu (X t) hv
  rw [(H.arc.mark t (Ioo_subset_Ioc_self ht)).fixed] at hbd
  have hpt : t∈Ioo p b := ⟨H.bounds.1.trans_lt ht.1,ht.2⟩
  rw [constant_side isPreconnected_Ioo (H.arc.cont.mono Ioo_subset_Ioc_self) hnX hq ht,
    ←constant_side isPreconnected_Ioc (critRead_continuous h.smooth c k).continuousOn hnA
      (Ioo_subset_Ioc_self hpt) (right_mem_Ioc.mpr (H.bounds.1.trans_lt hab)),
    ←two_reads_same_side h hk hp hfirst hpt]
  rcases (hnX t ht).lt_or_gt with hlt|hlt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hbd
    exact iff_of_true hlt (by linarith only [(abs_le.mp hbd).1,hlt])
  · rw [abs_of_pos (sub_pos.mpr hlt)] at hbd
    exact iff_of_false hlt.not_gt (by linarith only [(abs_le.mp hbd).2,hlt])

#print axioms center_shrink
#print axioms two_reads_same_side
#print axioms DaughterArc.left_side
end
end FeigenbaumTangency.LanfordFlipBox
