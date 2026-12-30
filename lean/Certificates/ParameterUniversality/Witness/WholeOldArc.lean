import Witness.ItineraryRegular

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

variable {f : ℝ→ℝ} {c d a z t x p b : ℝ} {k : ℕ}

def matchGraph (f : ℝ→ℝ) (c a z p b : ℝ) (k : ℕ) : Set (ℝ×ℝ) :=
  {w | w.1∈Icc p b ∧ Matches f c a z k w.1 w.2 ∧ physicalCycleReturn f k w=w.2}

theorem matchGraph_compact (hf : ContDiff ℝ shapeSmoothOrder f) :
    IsCompact (matchGraph f c a z p b k) := by
  have hc (j : ℕ) := (physicalCycleReturn_smooth hf j).continuous
  have hs : IsClosed {w : ℝ×ℝ | ∀ j<k,
      0≤(physicalCycleReturn f j w-c)*(physicalCycleReturn f j (a,z)-c)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((hc j).sub continuous_const).mul continuous_const)
  have hb : IsCompact (Icc p b ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  apply hb.of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter
      (((isClosed_Icc.preimage continuous_snd).inter hs).inter (isClosed_eq (hc k) continuous_snd))
  · exact fun w hw => ⟨hw.1,hw.2.1.1⟩

theorem ReversingOrbit.covers (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k) (h0 : 0<p) (h1 : b<1)
    (ha : a∈Ioo p b) (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    (hb : minimalPeriod (fun u => b*f u) c=k*2)
    (hpeak : Matches f c a z k p c) (hp : minimalPeriod (fun u => p*f u) c=k) :
    Icc p b ⊆ Prod.fst '' matchGraph f c a z p b k := by
  let S := Prod.fst '' matchGraph f c a z p b k
  have hclosed : IsClosed S := ((matchGraph_compact h.smooth).image continuous_fst).isClosed
  have hal : a∈S := by
    refine ⟨(a,z),⟨Ioo_subset_Icc_self ha,R.self_match,?_⟩,rfl⟩
    change IsPeriodicPt (fun u => a*f u) k z
    rw [←R.period]; exact isPeriodicPt_minimalPeriod _ _
  have hopen (t : ℝ) (ht : t∈Ioc p b) (hs : t∈S) : ∀ᶠ q in 𝓝[Ioc p b] t, q∈S := by
    obtain ⟨⟨u,y⟩,⟨_,hm,hfix⟩,he⟩ := hs
    change u=t at he
    subst u
    have hy : IsPeriodicPt (fun v => t*f v) k y := hfix
    have hav := avoids_in_gap hfirst hb hk ht hy
    have hr := R.regular h hk ⟨h0.trans ht.1,ht.2.trans_lt h1⟩ hm hy hav
    obtain ⟨Y,hY,hnear,_⟩ := cycle_germ h.smooth hfix (hr.trans_lt zero_lt_one).ne
    have hc : Tendsto (fun q => (q,Y q)) (𝓝 t) (𝓝 (t,y)) := by
      rw [←hY]
      exact continuousAt_id.prodMk hnear.self_of_nhds.1
    have hmatch := hc.eventually (R.near_match h hk hm hy hav)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,mem_nhdsWithin_of_mem_nhds hmatch,
      self_mem_nhdsWithin] with q hq hmq hi
    exact ⟨(q,Y q),⟨Ioc_subset_Icc_self hi,hmq,hq.2⟩,rfl⟩
  have hloc (t : ℝ) (ht : t∈Ioc p b) : ∀ᶠ u in 𝓝[Ioc p b] t, (t∈S ↔ u∈S) := by
    by_cases hs : t∈S
    · exact (hopen t ht hs).mono fun _ hu => iff_of_true hs hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hs)] with u hu
      exact iff_of_false hs hu
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · subst t
    refine ⟨(p,c),⟨ht,hpeak,?_⟩,rfl⟩
    change IsPeriodicPt (fun u => p*f u) k c
    rw [←hp]; exact isPeriodicPt_minimalPeriod _ _
  · exact (isPreconnected_Ioc.induction₂ (fun u v => u∈S ↔ v∈S) hloc
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
      (Ioo_subset_Ioc_self ha) (show t∈Ioc p b from ⟨e,ht.2⟩)).mp hal

structure OldArc (f : ℝ→ℝ) (c p b : ℝ) (k : ℕ) (Y : ℝ→ℝ) : Prop where
  center : Y p=c
  cont : ContinuousOn Y (Icc p b)
  period : ∀ t∈Icc p b, minimalPeriod (fun u => t*f u) (Y t)=k
  slope : ∀ t∈Icc p b, cycleSlope f k (t,Y t)≤0

theorem ReversingOrbit.whole (R : ReversingOrbit f c a z k)
    (h : AppendixAShape f c d) (hk : 1<k) (h0 : 0<p) (h1 : b<1)
    (ha : a∈Ioo p b) (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    (hb : minimalPeriod (fun u => b*f u) c=k*2)
    (hpeak : Matches f c a z k p c) (hp : minimalPeriod (fun u => p*f u) c=k) :
    ∃ Y, OldArc f c p b k Y ∧ Y a=z ∧ ∀ t∈Icc p b, Matches f c a z k t (Y t) := by
  classical
  let I := Icc p b
  let S := matchGraph f c a z p b k
  let g := invFunOn Prod.fst S
  let Y := fun t => (g t).2
  have hpar (t : ℝ) (ht : t∈I) : t∈Ioo (0:ℝ) 1 := ⟨h0.trans_le ht.1,ht.2.trans_lt h1⟩
  have hc : SurjOn Prod.fst S I := R.covers h hk h0 h1 ha hfirst hb hpeak hp
  have he (t : ℝ) (ht : t∈I) : (g t).1=t := hc.rightInvOn_invFunOn ht
  have hm : MapsTo g I S := hc.mapsTo_invFunOn
  have hi : InjOn Prod.fst S := by
    rintro ⟨t,x⟩ hx ⟨u,y⟩ hy htu
    change t=u at htu
    subst u
    exact Prod.ext rfl (R.unique h hk (hpar t hx.1) hx.2.1 hy.2.1 hx.2.2 hy.2.2)
  have hcont : ContinuousOn Y I := by
    letI : CompactSpace S := isCompact_iff_compactSpace.mp (matchGraph_compact h.smooth)
    let inv : I → S := fun q => ⟨g q,hm q.property⟩
    have hinj : Injective (S.restrict Prod.fst) :=
      fun x y e => Subtype.ext (hi x.property y.property e)
    have hEmb := continuous_fst.continuousOn.restrict.isClosedEmbedding hinj
    have hci : Continuous inv := by
      apply hEmb.isInducing.continuous_iff.mpr
      have eq : (S.restrict Prod.fst) ∘ inv = fun q : I => (q:ℝ) := funext fun q => he _ q.property
      rw [eq]
      exact continuous_subtype_val
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_snd.comp (continuous_subtype_val.comp hci))
  have hgraph (t : ℝ) (ht : t∈I) : (t,Y t)∈S := by
    have e : (t,Y t)=g t := Prod.ext (he t ht).symm rfl
    exact e.symm ▸ (hm ht)
  have hpc : IsPeriodicPt (fun u => p*f u) k c := by
    rw [←hp]; exact isPeriodicPt_minimalPeriod _ _
  have hpI : p∈I := left_mem_Icc.mpr (ha.1.trans ha.2).le
  have haI : a∈I := Ioo_subset_Icc_self ha
  have hYp : Y p=c := R.unique h hk (hpar p hpI) (hgraph p hpI).2.1 hpeak
    (hgraph p hpI).2.2 hpc
  have hpa : IsPeriodicPt (fun u => a*f u) k z := by
    rw [←R.period]; exact isPeriodicPt_minimalPeriod _ _
  have hYa : Y a=z := R.unique h hk R.param (hgraph a haI).2.1 R.self_match
    (hgraph a haI).2.2 hpa
  refine ⟨Y,⟨hYp,hcont,?_,?_⟩,hYa,fun t ht => (hgraph t ht).2.1⟩
  · intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t; rwa [hYp]
    have ht' : IsPeriodicPt (fun u => t*f u) k (Y t) := (hgraph t ht).2.2
    exact R.exact h hk (hgraph t ht).2.1 ht' (avoids_in_gap hfirst hb hk ⟨e,ht.2⟩ ht')
  · intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      rw [hYp]
      exact (h.superstable_center (by omega : 0<k) hpc).1.deriv.le
    have ht' : IsPeriodicPt (fun u => t*f u) k (Y t) := (hgraph t ht).2.2
    exact R.regular h hk (hpar t ht) (hgraph t ht).2.1 ht'
      (avoids_in_gap hfirst hb hk ⟨e,ht.2⟩ ht')

#print axioms matchGraph_compact
#print axioms ReversingOrbit.covers
#print axioms ReversingOrbit.whole
end
end FeigenbaumTangency.LanfordFlipBox
