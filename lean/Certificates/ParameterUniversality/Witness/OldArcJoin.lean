import Witness.WholeOldArc

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X Y : ℝ→ℝ} {a b c d p w z : ℝ} {k n : ℕ}

theorem OldArc.fixed (H : OldArc f c p b k Y) (t : ℝ) (ht : t∈Icc p b) :
    physicalCycleReturn f k (t,Y t)=Y t := by
  rw [←H.period t ht]
  exact iterate_minimalPeriod

/-- Uniqueness against a partial continuation, without assuming that
either branch is attracting throughout their overlap. -/
theorem OldArc.agree (H : OldArc f c p b k Y) (hf : ContDiff ℝ shapeSmoothOrder f)
    (hp : p≤w) (hb : w≤b) (hX : ContinuousOn X (Icc p w)) (hc : X p=c)
    (hper : ∀ t∈Icc p w, minimalPeriod (fun u => t*f u) (X t)=k) :
    EqOn Y X (Icc p w) := by
  let I := Icc p w
  have hsub : I⊆Icc p b := Icc_subset_Icc_right hb
  have hY := H.cont.mono hsub
  have hfix (t : ℝ) (ht : t∈I) : physicalCycleReturn f k (t,X t)=X t := by
    rw [←hper t ht]; exact iterate_minimalPeriod
  let P := fun u v => (Y u=X u ↔ Y v=X v)
  have hloc (u : ℝ) (hu : u∈I) : ∀ᶠ v in 𝓝[I] u, P u v := by
    by_cases he : Y u=X u
    · obtain ⟨G,_,_,hG⟩ := cycle_germ hf (H.fixed u (hsub hu))
        ((H.slope u (hsub hu)).trans_lt zero_lt_one).ne
      have h1 : Tendsto (fun q => (q,Y q)) (𝓝[I] u) (𝓝 (u,Y u)) :=
        continuousWithinAt_id.prodMk (hY u hu)
      have h2 : Tendsto (fun q => (q,X q)) (𝓝[I] u) (𝓝 (u,Y u)) := by
        rw [he]; exact continuousWithinAt_id.prodMk (hX u hu)
      filter_upwards [h1.eventually hG,h2.eventually hG,self_mem_nhdsWithin] with q hq hq' hiq
      exact iff_of_true he ((hq (H.fixed q (hsub hiq))).symm.trans (hq' (hfix q hiq)))
    · have hd : ContinuousWithinAt (fun q => Y q-X q) I u := (hY u hu).sub (hX u hu)
      filter_upwards [hd.tendsto.eventually_ne (sub_ne_zero.mpr he)] with q hq
      exact iff_of_false he (sub_ne_zero.mp hq)
  intro q hq
  have eq := isPreconnected_Icc.induction₂ P hloc (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (left_mem_Icc.mpr hp) hq
  exact eq.mp (H.center.trans hc.symm)

theorem DaughterArc.matches_center (H : DaughterArc f (2^(n+1)) c p b a X)
    (h : AppendixAShape f c d) (hX : Tendsto X (𝓝[>] a) (𝓝 z))
    (hL : ReadsWord (fun u => p*f u) c n) (hR : ReadsWord (fun u => b*f u) c (n+1)) :
    Matches f c a z (2^(n+1)) p c := by
  refine ⟨Ioo_subset_Icc_self h.peak_interior,?_⟩
  intro j hj
  by_cases hj0 : j=0
  · subst j
    change 0≤(c-c)*_
    simp
  have hpos : 0<j := by omega
  have hb : j<2^(n+1+1) := by rw [pow_succ (2:ℕ) (n+1)]; omega
  have he : physicalCycleReturn f j (p,c)<c ↔ critRead f c j b<c :=
    (hL j hpos hj).trans ((leftWord_consistent hpos hj).trans (hR j hpos hb).symm)
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t => physicalCycleReturn f j (t,X t)) (𝓝[>] a)
      (𝓝 (physicalCycleReturn f j (a,z))) :=
    (physicalCycleReturn_smooth h.smooth j).continuous.continuousAt.tendsto.comp (hId.prodMk_nhds hX)
  have hs : ∀ᶠ t in 𝓝[>] a,
      physicalCycleReturn f j (t,X t)<c ↔ physicalCycleReturn f j (p,c)<c := by
    filter_upwards [Ioo_mem_nhdsGT H.bounds.2] with t ht'
    exact (H.center_sign h j hpos (by omega) _ (Ioo_subset_Ioc_self ht')).trans he.symm
  by_cases hlt : physicalCycleReturn f j (p,c)<c
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
      (sub_nonpos.mpr (le_of_tendsto ht (hs.mono fun _ e => (e.mpr hlt).le)))
  · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))
      (sub_nonneg.mpr (ge_of_tendsto ht (hs.mono fun _ e => le_of_not_gt (mt e.mp hlt))))

/-- A single mark of the old orbit on the closed gap and a doubled
mark on (a,b]. Both points of the exchanged pair tend to Y a. -/
structure JoinedCycles (f : ℝ→ℝ) (k : ℕ) (c p b a : ℝ) (Y X : ℝ→ℝ) : Prop where
  interior : a∈Ioo p b
  old : OldArc f c p b k Y
  itinerary : ∀ t∈Icc p b, Matches f c a (Y a) k t (Y t)
  daughter : DaughterArc f k c p b a X
  side : ∀ t∈Ioo a b, X t<c ↔ critRead f c k b<c
  stable : ∀ t∈Ioc a b, cycleSlope f (k*2) (t,X t)∈Ico (0:ℝ) 1
  multiplier_limit : Tendsto (fun t => cycleSlope f (k*2) (t,X t)) (𝓝[>] a) (𝓝 1)
  neutral : cycleSlope f k (a,Y a)= -1
  square : cycleSlope f (k*2) (a,Y a)=1
  marked_limit : Tendsto X (𝓝[>] a) (𝓝 (Y a))
  partner_limit : Tendsto (fun t => physicalCycleReturn f k (t,X t)) (𝓝[>] a) (𝓝 (Y a))

theorem join_cycles (h : AppendixAShape f c d)
    (h0 : 0<p) (h1 : b<1)
    (hp : minimalPeriod (fun u => p*f u) c=2^(n+1))
    (hb : minimalPeriod (fun u => b*f u) c=2^(n+1)*2)
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)*2) p b)
    (hL : ReadsWord (fun u => p*f u) c n) (hR : ReadsWord (fun u => b*f u) c (n+1))
    (hmerge : CoalescingBranch f (2^(n+1)) c p b) :
    ∃ a Y X, JoinedCycles f (2^(n+1)) c p b a Y X := by
  obtain ⟨a,ha,X,H,hside,hstable,hlimit,z,hz,_,hper,hd,hsq,hX,hV⟩ := hmerge
  have hk : 1<(2:ℕ)^(n+1) := one_lt_pow₀ (by decide) (by omega)
  have hpz : IsPeriodicPt (fun u => a*f u) (2^(n+1)) z := by
    rw [←hper]; exact isPeriodicPt_minimalPeriod _ _
  have R : ReversingOrbit f c a z (2^(n+1)) :=
    ⟨⟨h0.trans ha.1,ha.2.trans h1⟩,hz,hper,
      fun j _ => avoids_in_gap hfirst hb hk (Ioo_subset_Ioc_self ha) hpz j,
      hd.trans_lt (by norm_num)⟩
  obtain ⟨Y,hY,heq,hmatch⟩ := R.whole h hk h0 h1 ha hfirst hb
    (H.matches_center h hX hL hR) hp
  subst z
  exact ⟨a,Y,X,ha,hY,hmatch,H,hside,hstable,hlimit,hd,hsq,hX,hV⟩

theorem JoinedCycles.first_le {u : ℝ} (J : JoinedCycles f k c p b a Y X)
    (hatt : ∀ t∈Ico p u, |cycleSlope f k (t,Y t)|<1) : u≤a := by
  by_contra! hlt
  have h := hatt a ⟨J.interior.1.le,hlt⟩
  rw [J.neutral,abs_neg,abs_one] at h
  exact (lt_irrefl _ h)

#print axioms OldArc.agree
#print axioms DaughterArc.matches_center
#print axioms join_cycles
#print axioms JoinedCycles.first_le
end
end FeigenbaumTangency.LanfordFlipBox
