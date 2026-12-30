import Witness.CriticalSide

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X Z : ℝ→ℝ} {a b c d p w r : ℝ} {k : ℕ}

theorem DaughterArc.slope_nonneg (H : DaughterArc f k c p b a X)
    (h : AppendixAShape f c d) (hk : 0<k) (hp : 0<p) (hw : w∈Ioo b r) (hr : r<1)
    (hper : IsPeriodicPt (fun z => p*f z) k c)
    (hfirst : firstNewAfter (fun t x => t*f x) c (k*2) p b)
    (hnext : firstNewAfter (fun t x => t*f x) c (k*2*2) b r)
    (hZ : ContinuousOn Z (Icc b w)) (hZb : Z b=c)
    (hZper : ∀ t∈Icc b w, minimalPeriod (fun z => t*f z) (Z t)=k*2)
    (hneg : deriv ((fun z => w*f z)^[k*2]) (Z w)< -1)
    (hopp : (Z w-c)*(critRead f c k w-c)<0)
    {q : ℝ} (hq : q∈Ioo a b) :
    0≤cycleSlope f (k*2) (q,X q) := by
  have hbI := left_mem_Icc.mpr hw.1.le
  have hwI := right_mem_Icc.mpr hw.1.le
  have hqI := Ioo_subset_Ioc_self hq
  have hq0 : 0<q := (hp.trans_le H.bounds.1).trans hq.1
  have hw1 := hw.2.trans hr
  have hcper := hZper b hbI
  rw [hZb] at hcper
  have hno (t : ℝ) (ht : t∈Ioc b w) (j : ℕ) : ((fun z => t*f z)^[j]) (Z t)≠c := by
    intro e
    have he : IsPeriodicPt (fun z => t*f z) (k*2) (Z t) := by
      rw [←hZper t (Ioc_subset_Icc_self ht)]
      exact isPeriodicPt_minimalPeriod _ _
    have hf := (he.apply_iterate j).mul_const 2
    rw [e] at hf
    exact (ht.2.trans_lt hw.2).not_ge (hnext.2 ⟨ht.1,hf⟩)
  have hA (t : ℝ) (ht : t∈Icc b w) : critRead f c k t≠c := by
    intro e
    have he : IsPeriodicPt (fun z => t*f z) k c := e
    rcases ht.1.eq_or_lt with e'|e'
    · subst t
      have hl := he.minimalPeriod_le hk
      omega
    exact (ht.2.trans_lt hw.2).not_ge (hnext.2 ⟨e',(he.mul_const 2).mul_const 2⟩)
  have hxw := (H.left_side h hk hper hfirst hq).trans
    (constant_side isPreconnected_Icc (critRead_continuous h.smooth c k).continuousOn hA hbI hwI)
  have hflip : (X q-c)*(Z w-c)<0 := by
    rcases mul_neg_iff.mp hopp with ⟨hz,hc⟩|⟨hz,hc⟩
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (hxw.mpr (sub_neg.mp hc))) hz
    · have hlt := lt_of_le_of_ne (le_of_not_gt (mt hxw.mp (sub_pos.mp hc).not_gt))
        (H.avoids q hq 0).symm
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hz
  have hside (j : ℕ) (hj : 0<j) (hj' : j<k*2) :
      c ∉ uIcc (((fun z => q*f z)^[j]) (X q)) (((fun z => w*f z)^[j]) (Z w)) := by
    let U := fun t => physicalCycleReturn f j (t,X t)
    let V := fun t => physicalCycleReturn f j (t,Z t)
    have hmid : physicalCycleReturn f j (b,c)≠c := by
      intro he
      have hle := (show IsPeriodicPt (fun z => b*f z) j c from he).minimalPeriod_le hj
      exact hj'.not_ge (hcper.symm.trans_le hle)
    have hU (t : ℝ) (ht : t∈Ioc a b) : U t≠c := by
      rcases ht.2.eq_or_lt with e|e
      · subst t; unfold U; rw [H.arc.center]; exact hmid
      exact H.avoids _ ⟨ht.1,e⟩ j
    have hV (t : ℝ) (ht : t∈Icc b w) : V t≠c := by
      rcases ht.1.eq_or_lt with e|e
      · subst t; unfold V; rw [hZb]; exact hmid
      exact hno _ ⟨e,ht.2⟩ j
    have hcont := (physicalCycleReturn_smooth h.smooth j).continuous
    have hu : ContinuousOn U (Ioc a b) := hcont.comp_continuousOn (continuousOn_id.prodMk H.arc.cont)
    have hv : ContinuousOn V (Icc b w) := hcont.comp_continuousOn (continuousOn_id.prodMk hZ)
    have he : U b=V b := by unfold U V; rw [H.arc.center,hZb]
    have hiff : U q<c ↔ V w<c := by
      rw [constant_side isPreconnected_Ioc hu hU hqI (right_mem_Ioc.mpr H.bounds.2),he]
      exact constant_side isPreconnected_Icc hv hV hbI hwI
    change c ∉ uIcc (U q) (V w)
    intro hmem
    rcases mem_uIcc.mp hmem with h'|h'
    · exact (hiff.mp (h'.1.lt_of_ne (hU _ hqI))).not_ge h'.2
    · exact (hiff.mpr (h'.1.lt_of_ne (hV _ hwI))).not_ge h'.2
  have hZw := marked_graph_inside h (by omega : 1<k*2) isPreconnected_Icc hbI hZ hZb hZper w hwI
  have hprod := opposite_mark_product h (by omega : 0<k*2)
    ⟨hq0,hq.2.trans (hw.1.trans hw1)⟩ ⟨hq0.trans (hq.2.trans hw.1),hw1⟩
    (H.inside q hqI) hZw hflip hside
  exact le_of_not_gt fun hlt => hprod.not_gt
    (mul_pos_of_neg_of_neg hlt (hneg.trans (by norm_num)))

/-- The exact attracting continuation from b in the direction of p,
including all sequential limits. A full-period limit inside the gap
must have multiplier +1. Period loss forces a half-period flip candidate. -/
def BackwardContinuation (f : ℝ→ℝ) (k : ℕ) (c p b : ℝ) : Prop :=
  ∃ a X, DaughterArc f k c p b a X ∧
    (∀ t∈Ioo a b, X t<c ↔ critRead f c k b<c) ∧
    (∀ t∈Ioc a b, cycleSlope f (k*2) (t,X t)∈Ico (0:ℝ) 1) ∧
    ∀ (q : ℕ→ℝ) (x : ℝ), (∀ j, q j∈Ioc a b) → Tendsto q atTop (𝓝 a) →
      Tendsto (X ∘ q) atTop (𝓝 x) → x≠c ∧
      ((minimalPeriod (fun z => a*f z) x=k*2 ∧ (a=p ∨ cycleSlope f (k*2) (a,x)=1)) ∨
       (minimalPeriod (fun z => a*f z) x=k ∧ cycleSlope f k (a,x)= -1 ∧
        cycleSlope f (k*2) (a,x)=1))

theorem backward_continuation {n : ℕ}
    (h : AppendixAShape f c d) (hp : 0<p) (hpb : p<b) (hw : w∈Ioo b r) (hr : r<1)
    (hper : minimalPeriod (fun z => p*f z) c=2^n)
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)) p b)
    (hnext : firstNewAfter (fun t x => t*f x) c (2^(n+1+1)) b r)
    (hZ : ContinuousOn Z (Icc b w)) (hZb : Z b=c)
    (hZper : ∀ t∈Icc b w, minimalPeriod (fun z => t*f z) (Z t)=2^(n+1))
    (hneg : deriv ((fun z => w*f z)^[2^(n+1)]) (Z w)< -1)
    (hopp : (Z w-c)*(critRead f c (2^n) w-c)<0) :
    BackwardContinuation f (2^n) c p b := by
  have hbper := hZper b (left_mem_Icc.mpr hw.1.le)
  rw [hZb] at hbper
  obtain ⟨a,X,H⟩ := daughter_from_center h hpb hfirst hbper
  have hk : 0<(2:ℕ)^n := by positivity
  have hpc : IsPeriodicPt (fun z => p*f z) (2^n) c := by
    rw [←hper]; exact isPeriodicPt_minimalPeriod _ _
  rw [pow_succ (2:ℕ) (n+1),pow_succ (2:ℕ) n] at hnext
  rw [pow_succ (2:ℕ) n] at hfirst hZper hneg hbper
  have hsign (t : ℝ) (ht : t∈Ioc a b) : cycleSlope f (2^n*2) (t,X t)∈Ico (0:ℝ) 1 := by
    refine ⟨?_,(abs_lt.mp (H.arc.mark _ ht).stable).2⟩
    rcases ht.2.eq_or_lt with e|e
    · subst t
      have hbc : IsPeriodicPt (fun z => b*f z) (2^n*2) c := by
        rw [←hbper]; exact isPeriodicPt_minimalPeriod _ _
      rw [H.arc.center]
      exact (h.superstable_center (by positivity) hbc).1.deriv.ge
    exact H.slope_nonneg h hk hp hw hr hpc hfirst hnext hZ hZb hZper hneg hopp ⟨ht.1,e⟩
  refine ⟨a,X,H,fun t ht => H.left_side h hk hpc hfirst ht,hsign,?_⟩
  intro q x hq hl hy
  have hlim := H.limits q x hq hl hy
  have hn : 0≤cycleSlope f (2^n*2) (a,x) :=
    ge_of_tendsto ((cycleSlope_continuous h.smooth _).continuousAt.tendsto.comp (hl.prodMk_nhds hy))
      (.of_forall fun j => (hsign _ (hq j)).1)
  have hx : x≠c := by
    intro he
    subst x
    rcases H.bounds.1.eq_or_lt with e|e
    · subst a
      rcases hlim with hh|hh
      · have heq := hper.symm.trans hh.1
        omega
      · have hzero : cycleSlope f (2^n) (p,c)=0 := (h.superstable_center hk hpc).1.deriv
        exact (by norm_num : (0:ℝ)≠ -1) (hzero.symm.trans hh.2.1)
    · apply H.bounds.2.not_ge
      apply hfirst.2
      refine ⟨e,?_⟩
      rcases hlim with hh|hh
      · rw [←hh.1]; exact isPeriodicPt_minimalPeriod _ _
      · rw [←hh.1]; exact (isPeriodicPt_minimalPeriod _ _).mul_const 2
  refine ⟨hx,?_⟩
  rcases hlim with hh|hh
  · exact Or.inl ⟨hh.1,hh.2.2.imp_right (fun e => (abs_of_nonneg hn).symm.trans e)⟩
  · exact Or.inr hh

#print axioms DaughterArc.slope_nonneg
#print axioms backward_continuation
end
end FeigenbaumTangency.LanfordFlipBox
