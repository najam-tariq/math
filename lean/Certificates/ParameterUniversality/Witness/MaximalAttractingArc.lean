import Witness.AttractingGerms

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X Y : ℝ→ℝ} {m : ℕ} {a b c l p : ℝ}

structure StableArc (f : ℝ→ℝ) (m : ℕ) (c b : ℝ) (I : Set ℝ) (X : ℝ→ℝ) : Prop where
  center : X b=c
  cont : ContinuousOn X I
  mark : ∀ q∈I, StableMark f m q (X q)

theorem StableArc.restrict {I J : Set ℝ} (h : StableArc f m c b I X) (hJ : J⊆I) :
    StableArc f m c b J X := ⟨h.center,h.cont.mono hJ,fun q hq => h.mark q (hJ hq)⟩

theorem StableArc.agree {I : Set ℝ} (hX : StableArc f m c b I X) (hY : StableArc f m c b I Y)
    (hf : ContDiff ℝ shapeSmoothOrder f) (hi : IsPreconnected I) (hb : b∈I) :
    EqOn X Y I := by
  let P := fun u v => (X u=Y u ↔ X v=Y v)
  have hloc (u : ℝ) (hu : u∈I) : ∀ᶠ v in 𝓝[I] u, P u v := by
    by_cases he : X u=Y u
    · have hx := hX.mark u hu
      obtain ⟨G,_,_,hG⟩ := cycle_germ hf hx.fixed (abs_lt.mp hx.stable).2.ne
      have h1 : Tendsto (fun q => (q,X q)) (𝓝[I] u) (𝓝 (u,X u)) :=
        continuousWithinAt_id.prodMk (hX.cont u hu)
      have h2 : Tendsto (fun q => (q,Y q)) (𝓝[I] u) (𝓝 (u,X u)) := by
        rw [he]
        exact continuousWithinAt_id.prodMk (hY.cont u hu)
      filter_upwards [h1.eventually hG,h2.eventually hG,self_mem_nhdsWithin] with q hq hq' hiq
      exact iff_of_true he ((hq (hX.mark q hiq).fixed).symm.trans (hq' (hY.mark q hiq).fixed))
    · have hd : ContinuousWithinAt (fun q => X q-Y q) I u := (hX.cont u hu).sub (hY.cont u hu)
      filter_upwards [hd.tendsto.eventually_ne (sub_ne_zero.mpr he)] with q hq
      exact iff_of_false he (sub_ne_zero.mp hq)
  intro q hq
  have eq := hi.induction₂ P hloc (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hb hq
  exact eq.mp (hX.center.trans hY.center.symm)

def Reaches (f : ℝ→ℝ) (m : ℕ) (c b p : ℝ) : Set ℝ :=
  {a | a∈Icc p b ∧ ∃ X, StableArc f m c b (Icc a b) X}

/-- Shrink each local germ to a closed left interval and join at a common mark. -/
theorem StableArc.join (hX : StableArc f m c b (Icc a b) X)
    (hl : l≤a) (ha : a≤b) (hp : p≤l) (he : Y a=X a)
    (hY : ∀ q∈Icc l a, ContinuousAt Y q ∧ StableMark f m q (Y q)) :
    l∈Reaches f m c b p := by
  let Z := fun q => if q<a then Y q else X q
  have hL : EqOn Z Y (Icc l a) := by
    intro q hq
    rcases hq.2.eq_or_lt with e|e
    · rw [e]; simp [Z,he]
    · exact if_pos e
  have hR : EqOn Z X (Icc a b) := fun q hq => if_neg hq.1.not_gt
  have hcont : ContinuousOn Y (Icc l a) := fun q hq => (hY q hq).1.continuousWithinAt
  refine ⟨⟨hp,hl.trans ha⟩,Z,(hR (right_mem_Icc.mpr ha)).trans hX.center,?_,?_⟩
  · rw [←Icc_union_Icc_eq_Icc hl ha]
    exact (hcont.congr hL).union_of_isClosed (hX.cont.congr hR) isClosed_Icc isClosed_Icc
  · intro q hq
    rcases Icc_subset_Icc_union_Icc (b:=a) hq with h|h
    · rw [hL h]; exact (hY q h).2
    · rw [hR h]; exact hX.mark q h

/-- The lower endpoint is the infimum of all closed continuation
intervals back from the specified mark, without assuming a uniform
radius for the implicit function theorem. -/
theorem maximal_stable_arc (hf : ContDiff ℝ shapeSmoothOrder f) (hm : 0 < m)
    (hp : p<b) (hc : StableMark f m b c) :
    ∃ a∈Ico p b, ∃ X, StableArc f m c b (Ioc a b) X ∧
      ∀ l∈Reaches f m c b p, a≤l := by
  classical
  let S := Reaches f m c b p
  obtain ⟨Y,he,hY,_⟩ := stable_germ hf hm hc
  obtain ⟨l,r,hlr,hg⟩ := hY.exists_Ioo_subset
  obtain ⟨t,ht,htb⟩ := exists_between (max_lt hp hlr.1)
  have hs : t∈S := by
    have hg' (q : ℝ) (hq : q∈Icc t b) := hg (show q∈Ioo l r from
      ⟨((le_max_right _ _).trans_lt ht).trans_le hq.1,hq.2.trans_lt hlr.2⟩)
    exact ⟨⟨(le_max_left _ _).trans ht.le,htb.le⟩,Y,he,
      fun q hq => (hg' q hq).1.continuousWithinAt,fun q hq => (hg' q hq).2⟩
  have hn : S.Nonempty := ⟨t,hs⟩
  have hlow : p∈lowerBounds S := fun _ h => h.1.1
  let a := sInf S
  have hle (l : ℝ) (hl : l∈S) : a≤l := csInf_le ⟨p,hlow⟩ hl
  have hab := (hle t hs).trans_lt htb
  let I := Ioc a b
  have existsArc (q : I) : ∃ u, u<q.val ∧ ∃ X, StableArc f m c b (Icc u b) X := by
    obtain ⟨u,hu,hq⟩ := exists_lt_of_csInf_lt hn (show sInf S<q.val from q.property.1)
    exact ⟨u,hq,hu.2⟩
  choose u hu V hv using existsArc
  let X := fun q => if h : q∈I then V ⟨q,h⟩ q else 0
  have hx (q : ℝ) (hq : q∈I) : X q=V ⟨q,hq⟩ q := dif_pos hq
  have hb : b∈I := right_mem_Ioc.mpr hab
  refine ⟨a,⟨le_csInf hn hlow,hab⟩,X,⟨(hx b hb).trans (hv ⟨b,hb⟩).center,?_,?_⟩,hle⟩
  · intro q hq
    let i : I := ⟨q,hq⟩
    have hqi : u i<q := hu i
    have hnear : Icc (u i) b∈𝓝[I] q := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hqi),self_mem_nhdsWithin] with y hy hy'
      exact ⟨le_of_lt hy,hy'.2⟩
    have hcont := ((hv i).cont q ⟨hqi.le,hq.2⟩).mono_of_mem_nhdsWithin hnear
    apply hcont.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hnear,self_mem_nhdsWithin] with y hy hy'
    let j : I := ⟨y,hy'⟩
    rw [hx y hy']
    exact ((hv j).restrict (Icc_subset_Icc (show u j≤y from (hu j).le) le_rfl)).agree
      ((hv i).restrict (Icc_subset_Icc hy.1 le_rfl)) hf isPreconnected_Icc
      (right_mem_Icc.mpr hy.2) (left_mem_Icc.mpr hy.2)
  · intro q hq
    rw [hx q hq]
    exact (hv ⟨q,hq⟩).mark q ⟨(hu ⟨q,hq⟩).le,hq.2⟩

#print axioms StableArc.agree
#print axioms StableArc.join
#print axioms maximal_stable_arc
end
end FeigenbaumTangency.LanfordFlipBox
