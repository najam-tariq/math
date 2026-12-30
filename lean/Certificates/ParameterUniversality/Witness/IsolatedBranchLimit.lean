import Witness.DaughterFromCenter

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

/-- One isolated cluster point of a bounded continuous real marking
forces convergence along the whole one-sided interval. -/
theorem isolated_mark_limit {X : ℝ→ℝ} {a b x : ℝ} {q : ℕ→ℝ} {P : ℝ→Prop}
    (hab : a<b) (hX : ContinuousOn X (Ioc a b))
    (hbd : ∀ t∈Ioc a b, X t∈Icc (0:ℝ) 1)
    (hmem : ∀ j, q j∈Ioo a b) (hq : Tendsto q atTop (𝓝 a))
    (hx : Tendsto (X ∘ q) atTop (𝓝 x))
    (hlim : ∀ (s : ℕ→ℝ) (z : ℝ), (∀ j, s j∈Ioc a b) → Tendsto s atTop (𝓝 a) →
      Tendsto (X ∘ s) atTop (𝓝 z) → P z)
    (hiso : ∀ᶠ z in 𝓝 x, P z → x=z) :
    Tendsto X (𝓝[>] a) (𝓝 x) := by
  obtain ⟨δ,hδ,hiso'⟩ := Metric.mem_nhds_iff.mp hiso
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min ε (δ/2)
  have hr : 0<r := lt_min hε (half_pos hδ)
  have hrδ : r<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hev : ∀ᶠ t in 𝓝[>] a, dist (X t) x≠r := by
    by_contra hn
    have hf : ∃ᶠ t in 𝓝[>] a, dist (X t) x=r := hn
    have ht : ∀ᶠ t in 𝓝[>] a, t∈Ioc a b :=
      mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Ioc_self
    obtain ⟨s,hs,he⟩ := exists_seq_forall_of_frequently (hf.and_eventually ht)
    obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).tendsto_subseq
      (x:=X ∘ s) (fun j => hbd _ (he j).2)
    have hz' : P z := hlim (s ∘ φ) z (fun j => (he (φ j)).2)
      ((hs.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop) hz
    have heq : dist z x=r := tendsto_nhds_unique (hz.dist (tendsto_const_nhds (x:=x)))
      (tendsto_const_nhds.congr (fun j => (he (φ j)).1.symm))
    have hez : x=z := hiso' (show z∈Metric.ball x δ from heq.trans_lt hrδ) hz'
    rw [←hez,dist_self] at heq
    exact hr.ne heq
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let I := Ioo a (min u b)
  have hI : I⊆Ioc a b := fun t ht => ⟨ht.1,(ht.2.trans_le (min_le_right _ _)).le⟩
  have hD : ContinuousOn (fun t => dist (X t) x) I := continuous_dist.comp_continuousOn ((hX.mono hI).prodMk continuousOn_const)
  obtain ⟨j,hj,hj'⟩ := ((hq.eventually (gt_mem_nhds (lt_min hu hab))).and
    (Metric.tendsto_nhds.mp hx r hr)).exists
  have hqI : q j∈I := ⟨(hmem j).1,hj⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hu hab)] with t ht
  by_contra! hge
  obtain ⟨v,hv,he⟩ := isPreconnected_Ioo.intermediate_value hqI ht hD
    (show r∈Icc (dist (X (q j)) x) (dist (X t) x) from ⟨le_of_lt hj',(min_le_left _ _).trans hge⟩)
  exact hsub (show v∈Ioo a u from ⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩) he

#print axioms isolated_mark_limit
end
end FeigenbaumTangency.LanfordFlipBox
