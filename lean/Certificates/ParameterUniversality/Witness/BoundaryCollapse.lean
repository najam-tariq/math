import Witness.IsolatedBranchLimit
import Witness.InteriorBoundary
import Witness.PairCoordinate

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X : ℝ→ℝ} {c d p b a x : ℝ} {n : ℕ}

theorem DaughterArc.paired_sides (H : DaughterArc f (2^(n+1)) c p b a X)
    (h : AppendixAShape f c d)
    (hR : ReadsWord (fun z => b*f z) c (n+1))
    (hside : ∀ t∈Ioo a b, X t<c ↔ critRead f c (2^(n+1)) b<c)
    {t : ℝ} (ht : t∈Ioo a b) :
    PairedSides (fun z => t*f z) c (X t) (2^(n+1)) := by
  let k := (2:ℕ)^(n+1)
  let F := fun z => t*f z
  have hk : 0<k := by unfold k; positivity
  have hmem := Ioo_subset_Ioc_self ht
  intro j hj
  change j<k at hj
  have he : (F^[j]) (X t)<c ↔ (F^[j+k]) (X t)<c := by
    by_cases hj0 : j=0
    · subst j
      rw [zero_add,iterate_zero_apply]
      exact (hside _ ht).trans (H.center_sign h k hk (by change k<k*2; omega) t hmem).symm
    have hjp : 0<j := by omega
    have hjk : j+k<k*2 := by omega
    have hleft := H.center_sign h j hjp (by change j<k*2; omega) t hmem
    have hright := H.center_sign h (j+k) (by omega) hjk t hmem
    have hw : critRead f c j b<c ↔ critRead f c (j+k) b<c := by
      have hm : 2^(n+1+1)=k*2 := pow_succ 2 (n+1)
      exact (hR j hjp (by rw [hm]; omega)).trans
        ((leftWord_consistent hjp hj).symm.trans ((second_half_word hjp hj).trans
          (hR (j+k) (by omega) (by rwa [hm])).symm))
    exact hleft.trans (hw.trans hright.symm)
  intro hh
  rcases mem_uIcc.mp hh with hh|hh
  · exact (he.mp (hh.1.lt_of_ne (H.avoids t ht j))).not_ge hh.2
  · exact (he.mpr (hh.1.lt_of_ne (H.avoids t ht (j+k)))).not_ge hh.2

private theorem paired_limit {k : ℕ} {q : ℕ→ℝ}
    (h : AppendixAShape f c d)
    (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    (ha : a∈Ioo p b)
    (hp : IsPeriodicPt (fun z => a*f z) (k*2) x)
    (hl : Tendsto q atTop (𝓝 a)) (hy : Tendsto (X ∘ q) atTop (𝓝 x))
    (hs : ∀ᶠ i in atTop, PairedSides (fun z => q i*f z) c (X (q i)) k) :
    PairedSides (fun z => a*f z) c x k := by
  let F := fun z => a*f z
  let V := fun j i => physicalCycleReturn f j (q i,X (q i))
  have ht (j : ℕ) : Tendsto (V j) atTop (𝓝 ((F^[j]) x)) :=
    (physicalCycleReturn_smooth h.smooth j).continuous.continuousAt.tendsto.comp (hl.prodMk_nhds hy)
  have hn (j : ℕ) : (F^[j]) x≠c := by
    intro e
    have he := hp.apply_iterate j
    rw [show ((fun z => a*f z)^[j]) x=c from e] at he
    exact ha.2.not_ge (hfirst.2 ⟨ha.1,he⟩)
  intro j hj hmem
  have aux (i l : ℕ) (hi : (F^[i]) x≤c) (hu : c≤(F^[l]) x) :
      ∀ᶠ s in atTop, V i s≤c ∧ c≤V l s := by
    filter_upwards [(ht i).eventually (gt_mem_nhds (hi.lt_of_ne (hn i))),
      (ht l).eventually (lt_mem_nhds (hu.lt_of_ne (hn l).symm))] with s hs1 hs2
    exact ⟨hs1.le,hs2.le⟩
  rcases mem_uIcc.mp hmem with hh|hh
  · obtain ⟨s,h1,h2⟩ := (hs.and (aux j (j+k) hh.1 hh.2)).exists
    exact h1 j hj (mem_uIcc.mpr (.inl h2))
  · obtain ⟨s,h1,h2⟩ := (hs.and (aux (j+k) j hh.1 hh.2)).exists
    exact h1 j hj (mem_uIcc.mpr (.inr h2))

/-- A continuous attracting orbit of doubled least period from the
boundary to the center, with both exchanged points tending to the
same point of the neutral half-period orbit. -/
def CoalescingBranch (f : ℝ→ℝ) (k : ℕ) (c p b : ℝ) : Prop :=
  ∃ a∈Ioo p b, ∃ X, DaughterArc f k c p b a X ∧
    (∀ t∈Ioo a b, X t<c ↔ critRead f c k b<c) ∧
    (∀ t∈Ioc a b, cycleSlope f (k*2) (t,X t)∈Ico (0:ℝ) 1) ∧
    Tendsto (fun t => cycleSlope f (k*2) (t,X t)) (𝓝[>] a) (𝓝 1) ∧
    ∃ x∈Icc (0:ℝ) 1, x≠c ∧ minimalPeriod (fun z => a*f z) x=k ∧
      cycleSlope f k (a,x)= -1 ∧ cycleSlope f (k*2) (a,x)=1 ∧
      Tendsto X (𝓝[>] a) (𝓝 x) ∧
      Tendsto (fun t => ((fun z => t*f z)^[k]) (X t)) (𝓝[>] a) (𝓝 x)

theorem coalescing_branch
    (h : AppendixAShape f c d)
    (hR : ReadsWord (fun z => b*f z) c (n+1))
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)*2) p b)
    (hExclude : ∀ a∈Ioo p b, NoFullContact (fun x => a*f x) c)
    (hInterior : InteriorContinuation f (2^(n+1)) c p b) :
    CoalescingBranch f (2^(n+1)) c p b := by
  let k := (2:ℕ)^(n+1)
  obtain ⟨a,ha,X,H,hside,hsign,hmult,hlim⟩ := hInterior
  have hdrop (q : ℕ→ℝ) (x : ℝ) (hq : ∀ j, q j∈Ioc a b)
      (hl : Tendsto q atTop (𝓝 a)) (hy : Tendsto (X ∘ q) atTop (𝓝 x)) :
      minimalPeriod (fun z => a*f z) x=k ∧ cycleSlope f k (a,x)= -1 := by
    obtain ⟨_,hone,hh⟩ := hlim q x hq hl hy
    refine hh.resolve_left fun hfull => ?_
    have hper : IsPeriodicPt (fun z => a*f z) (k*2) x := by
      rw [show k*2=minimalPeriod (fun z => a*f z) x from hfull.symm]
      exact isPeriodicPt_minimalPeriod _ _
    have hs : ∀ᶠ i in atTop, PairedSides (fun z => q i*f z) c (X (q i)) k := by
      filter_upwards [hl.eventually (gt_mem_nhds ha.2)] with i hi
      exact H.paired_sides h hR hside ⟨(hq i).1,hi⟩
    have hx : x∈Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto hy
      (.of_forall fun i => Ioo_subset_Icc_self (H.inside _ (hq i)))
    have hlt := hExclude a ha k (by unfold k; positivity) x hx hfull
      (paired_limit h hfirst ha hper hl hy hs)
    exact hlt.ne hone
  obtain ⟨x,hx,q,_,hmem,ht,hxlim⟩ := H.cluster
  have hq (j : ℕ) := Ioo_subset_Ioc_self (hmem j)
  obtain ⟨hper,hd⟩ := hdrop q x hq ht hxlim
  obtain ⟨hne,hone,_⟩ := hlim q x hq ht hxlim
  have hfix : physicalCycleReturn f k (a,x)=x := by
    change IsPeriodicPt (fun z => a*f z) k x
    rw [←hper]; exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨Y,hY,_,huniq⟩ := cycle_germ h.smooth hfix (by rw [hd]; norm_num)
  have hiso : ∀ᶠ z in 𝓝 x, physicalCycleReturn f k (a,z)=z → x=z := by
    have hc : ContinuousAt (fun z => (a,z)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.tendsto.eventually huniq] with z hz he
    exact hY.symm.trans (hz he)
  have hX : Tendsto X (𝓝[>] a) (𝓝 x) := by
    refine isolated_mark_limit (P:=fun z => physicalCycleReturn f k (a,z)=z) ha.2 H.arc.cont
      (fun _ hq => Ioo_subset_Icc_self (H.inside _ hq)) hmem ht hxlim ?_ hiso
    intro s z hs hl hz
    change IsPeriodicPt (fun t => a*f t) k z
    rw [←(hdrop s z hs hl hz).1]
    exact isPeriodicPt_minimalPeriod _ _
  refine ⟨a,ha,X,H,hside,hsign,hmult,x,hx,hne,hper,hd,hone,hX,?_⟩
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun t => physicalCycleReturn f k (t,X t)) (𝓝[>] a)
      (𝓝 (physicalCycleReturn f k (a,x))) :=
    (physicalCycleReturn_smooth h.smooth k).continuous.continuousAt.tendsto.comp (hId.prodMk_nhds hX)
  rw [hfix] at hT
  exact hT

#print axioms DaughterArc.paired_sides
#print axioms coalescing_branch
end
end FeigenbaumTangency.LanfordFlipBox
