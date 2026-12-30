import NT.DynamicalSystems.AutonomousAttractor.RoofQuotientTopology
import Mathlib.Topology.Ultrafilter

namespace AutonomousStrange.RoofClock

open Filter Function Set
open scoped Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (C : RoofClock X)

/-- The closed roof band over a base set. Both endpoints are included;
normalization makes the top endpoint the next section point. -/
def closedBand (K : Set X) : Set (X×ℝ) :=
  {q | q.1∈K ∧ 0≤q.2 ∧ q.2≤C.roof q.1}

def suspendedSet (K : Set X) : Set (RoofSpace C) :=
  C.normalize '' C.closedBand K

theorem isCompact_suspendedSet (hC : TopologicalData C) {K : Set X} (hK : IsCompact K)
    {R : ℝ} (hR : ∀ x∈K, C.roof x≤R) : IsCompact (C.suspendedSet K) := by
  have he : C.closedBand K = K ×ˢ Icc 0 R ∩ {q : X×ℝ | q.2≤C.roof q.1} := by
    ext q
    constructor
    · rintro ⟨hq,h0,h1⟩
      exact ⟨⟨hq,h0,h1.trans (hR _ hq)⟩,h1⟩
    · rintro ⟨⟨hq,h0,_⟩,h1⟩
      exact ⟨hq,h0,h1⟩
  apply IsCompact.image _ C.normalize_continuous
  rw [he]
  exact (hK.prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd (hC.roof.comp continuous_fst))

omit [TopologicalSpace X] in
theorem height_le_index (x : X) {s : ℝ} {n : ℤ} (h : C.height x n ≤ s) :
    n≤C.indexAt x s := by
  by_contra! hn
  have hm := (C.height_strictMono x).monotone (show C.indexAt x s+1≤n by omega)
  exact (not_le_of_gt (C.indexAt_spec x s).2) (hm.trans h)

omit [TopologicalSpace X] in
theorem time_index_nat_tendsto (x : X) (s : ℝ) :
    Tendsto (fun t : ℝ => (C.indexAt x (s+t)).toNat) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (C.height x (n:ℤ)-s)] with t ht
  have hn := C.height_le_index x (n := (n:ℤ)) (s := s+t) (by linarith)
  omega

omit [TopologicalSpace X] in
theorem time_index_eventually_nonneg (x : X) (s : ℝ) :
    ∀ᶠ t : ℝ in atTop, 0≤C.indexAt x (s+t) := by
  filter_upwards [eventually_ge_atTop (-s)] with t ht
  exact C.height_le_index x (n := 0) (by rw [height_zero]; linarith)

omit [TopologicalSpace X] in
theorem height_nat_tendsto (x : X) :
    Tendsto (fun n : ℕ => C.height x (n:ℤ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*C.lower) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos C.lower_pos).2 tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n => by
    have h' := C.linear_le_height x (n := (n:ℤ)) (Int.natCast_nonneg n)
    simpa using h') h

omit [TopologicalSpace X] in
theorem time_at_height (z : RoofSpace C) (s : ℝ) (n : ℕ) :
    C.topologicalTime (C.height z.val.1 (n:ℤ)-z.val.2+s) z =
      C.normalize (C.iterate (n:ℤ) z.val.1,s) := by
  let t := C.height z.val.1 (n:ℤ)-z.val.2+s
  refine RoofSpace.ext ?_
  change C.move t z.val=C.move 0 (C.iterate (n:ℤ) z.val.1,s)
  have he : C.branch t (n:ℤ) z.val=(C.iterate (n:ℤ) z.val.1,s) :=
    Prod.ext rfl (by change z.val.2+t-C.height z.val.1 (n:ℤ)=s; dsimp [t]; ring)
  rw [← he,C.normalize_branch]

/-- If the section trajectory stays in a compact set and has forward
limit set K, the entire forward limit set in physical time is the
closed roof band over K, projected to the suspension. -/
theorem forwardLimit_eq_suspendedSet [T2Space X] (hC : TopologicalData C)
    {R : ℝ} (hR : ∀ x, C.roof x≤R) (z : RoofSpace C) {D K : Set X}
    (hD : IsCompact D) (hOrbit : ∀ n : ℕ, C.iterate (n:ℤ) z.val.1∈D)
    (hLimit : {x | MapClusterPt x atTop (fun n : ℕ => C.iterate (n:ℤ) z.val.1)}=K) :
    {y | MapClusterPt y atTop (fun t : ℝ => C.topologicalTime t z)}=C.suspendedSet K := by
  letI : T2Space (RoofSpace C) := C.t2_roofSpace hC
  let out (t : ℝ) := C.topologicalTime t z
  let rep (t : ℝ) := (out t).val
  let idx (t : ℝ) := C.indexAt z.val.1 (z.val.2+t)
  let k (t : ℝ) := (idx t).toNat
  let visit (n : ℕ) := C.iterate (n:ℤ) z.val.1
  have hNormalize (t : ℝ) : C.normalize (rep t)=out t :=
    RoofSpace.ext (C.move_zero (out t).val (out t).inRoof)
  have hFirst : (visit ∘ k) =ᶠ[atTop] (Prod.fst ∘ rep) := by
    filter_upwards [C.time_index_eventually_nonneg z.val.1 z.val.2] with t ht
    change C.iterate ((idx t).toNat:ℤ) z.val.1=C.iterate (idx t) z.val.1
    rw [Int.toNat_of_nonneg ht]
  ext y
  change MapClusterPt y atTop out ↔ y∈C.suspendedSet K
  constructor
  · intro hy
    obtain ⟨U,hU,hyU⟩ := mapClusterPt_iff_ultrafilter.mp hy
    have hBandAt : ∀ᶠ t in atTop, rep t∈D ×ˢ Icc 0 R := by
      filter_upwards [hFirst] with t ht
      refine ⟨?_,(out t).inRoof.1,(out t).inRoof.2.le.trans (hR _)⟩
      change (rep t).1∈D
      change visit (k t)=(rep t).1 at ht
      rw [← ht]
      exact hOrbit (k t)
    have hBand := hBandAt.filter_mono hU
    obtain ⟨q,_,hQ⟩ := (hD.prod isCompact_Icc).exists_mapClusterPt_of_frequently hBand.frequently
    have hRep : Tendsto rep (U : Filter ℝ) (𝓝 q) := by
      have hCluster : ClusterPt q (U.map rep : Filter (X×ℝ)) := hQ
      exact (Ultrafilter.clusterPt_iff.mp hCluster)
    have hImage : Tendsto out (U : Filter ℝ) (𝓝 (C.normalize q)) :=
      (C.normalize_continuous.continuousAt.tendsto.comp hRep).congr hNormalize
    have hY := tendsto_nhds_unique hImage hyU
    have hQK : q.1∈K := by
      rw [← hLimit]
      change MapClusterPt q.1 atTop visit
      have hQ' := hQ.continuousAt_comp continuous_fst.continuousAt
      have hk : Tendsto k (U : Filter ℝ) atTop :=
        (C.time_index_nat_tendsto z.val.1 z.val.2).mono_left hU
      exact (hQ'.congrFun (hFirst.filter_mono hU).symm).of_comp hk
    have hNonneg : 0≤q.2 :=
      (isClosed_le continuous_const continuous_snd).mem_of_mapClusterPt hQ
        (Eventually.of_forall fun t => (out t).inRoof.1)
    have hBelow : q.2≤C.roof q.1 :=
      (isClosed_le continuous_snd (hC.roof.comp continuous_fst)).mem_of_mapClusterPt hQ
        (Eventually.of_forall fun t => (out t).inRoof.2.le)
    exact ⟨q,⟨hQK,hNonneg,hBelow⟩,hY⟩
  · rintro ⟨q,hq,rfl⟩
    have hQ : MapClusterPt q.1 atTop visit := by simpa only [← hLimit] using hq.1
    let τ (n : ℕ) := C.height z.val.1 (n:ℤ)-z.val.2+q.2
    have hτ : Tendsto τ atTop atTop := by
      unfold τ
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ (C.height_nat_tendsto z.val.1))
    have hCont : Continuous (fun x => C.normalize (x,q.2)) :=
      C.normalize_continuous.comp (continuous_id.prodMk continuous_const)
    have hm := hQ.continuousAt_comp hCont.continuousAt
    exact (hm.congrFun (Eventually.of_forall fun n => (C.time_at_height z q.2 n).symm)).of_comp hτ

#print axioms isCompact_suspendedSet
#print axioms forwardLimit_eq_suspendedSet

end
end AutonomousStrange.RoofClock
