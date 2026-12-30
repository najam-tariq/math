import NT.DynamicalSystems.SpatialUniversality.EscapingGap

namespace FeigenbaumSpatial
open Set Filter Function
open scoped Topology
noncomputable section

open Metric

def trappingSet (a : ℝ) (F : ℝ→ℝ) := dyadicCantor F (shrink a) (core a)

structure TrappingDynamics (a : ℝ) (F : ℝ→ℝ) : Prop where
  compact : IsCompact (trappingSet a F)
  infinite : (trappingSet a F).Infinite
  invariant : F '' trappingSet a F=trappingSet a F
  contains : ∀ k : ℕ, (F^[k]) 0∈trappingSet a F
  nested : Antitone (dyadicBands F (shrink a) (core a))
  cycles : ∀ n j : ℕ, j<2^n →
    F '' dyadicBand F (shrink a) (core a) n j=dyadicBand F (shrink a) (core a) n ((j+1)%2^n)
  disjoint : ∀ n i j : ℕ, i<2^n → j<2^n → i≠j →
    Disjoint (dyadicBand F (shrink a) (core a) n i) (dyadicBand F (shrink a) (core a) n j)
  exceptions : {x∈core a | ¬Tendsto (fun k : ℕ => infDist ((F^[k]) x) (trappingSet a F))
    atTop (𝓝 0)}.Countable

variable {a : ℝ} {F : ℝ→ℝ}

private theorem eventually_small {A : ℕ→Set ℝ} (hc : ∀ n, IsCompact (A n))
    (hn : Antitone A) {ε : ℝ} (he : 0<ε) :
    ∃ n, ∀ x∈A n, infDist x (⋂ k, A k)<ε := by
  let B := fun n => A n ∩ {x | ε≤ infDist x (⋂ k, A k)}
  by_contra! bad
  have hcomp (n : ℕ) : IsCompact (B n) :=
    (hc n).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  have hmono (n : ℕ) : B (n+1)⊆B n :=
    inter_subset_inter_left _ (hn (Nat.le_succ n))
  have hne (n : ℕ) : (B n).Nonempty := by
    obtain ⟨x,hx,hb⟩ := bad n
    exact ⟨x,hx,hb⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hmono hne (hcomp 0) (fun n => (hcomp n).isClosed)
  have hxA : x∈⋂ k, A k := mem_iInter.mpr fun k => (mem_iInter.mp hx k).1
  have hdist : ε≤ infDist x (⋂ k, A k) := (mem_iInter.mp hx 0).2
  exact he.not_ge (hdist.trans_eq (infDist_zero_of_mem hxA))

theorem LinearModel.trapping (h : LinearModel a F) : TrappingDynamics a F := by
  let A := dyadicBands F (shrink a) (core a)
  let K := trappingSet a F
  have hS : Continuous (shrink a) := by unfold shrink; fun_prop
  have hc (n : ℕ) : IsCompact (A n) :=
    dyadic_level_compact isCompact_Icc h.smooth.continuous hS n
  have hm := h.bands
  have hK : IsCompact K := (isCompact_Icc : IsCompact (core a)).of_isClosed_subset
    (dyadic_cantor_closed isCompact_Icc h.smooth.continuous hS) hm.cantor_subset
  have h0 : (0:ℝ)∈K := by
    apply mem_iInter.mpr
    intro n
    have he : ((shrink a)^[n]) 0=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih]; simp [shrink]
    exact mem_dyadicBands.mpr ⟨0,by positivity,0,⟨0,⟨neg_nonpos.mpr h.a_pos.le,zero_le_one⟩,he⟩,rfl⟩
  have horb (k : ℕ) : (F^[k]) 0∈K := hm.cantor_mapF.iterate k h0
  refine ⟨hK,?_,Subset.antisymm hm.cantor_mapF.image_subset
    (hm.cantor_surj isCompact_Icc h.smooth.continuous hS),horb,hm.level_nested,
    hm.cycle_image,hm.bands_disjoint,?_⟩
  · have hi : Injective (fun n : ℕ => (-a)^n) := by
      intro m n he
      have habs := congrArg abs he
      simp only [abs_pow,abs_neg,abs_of_pos h.a_pos] at habs
      exact pow_right_injective₀ h.a_pos (by linarith only [h.a_upper] : a≠1) habs
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    change (-a)^n∈trappingSet a F
    rw [←(h.identities.2.2 n).1]
    exact horb _
  · apply (countable_iUnion h.avoidance_countable).mono
    rintro x ⟨hx,hbad⟩
    by_contra hno
    apply hbad
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n,hn⟩ := eventually_small hc hm.level_nested he
    have hevent : ∃ j : ℕ, (F^[j]) x∈((shrink a)^[n]) '' core a := by
      by_contra! hh
      exact hno (mem_iUnion.mpr ⟨n,hx,hh⟩)
    obtain ⟨j,hj⟩ := hevent
    have hmem : (F^[j]) x∈A n := mem_dyadicBands.mpr ⟨0,by positivity,_,hj,rfl⟩
    have hmap : MapsTo F (A n) (A n) := fun _ hy => (hm.level_onto n).subset (mem_image_of_mem _ hy)
    filter_upwards [eventually_ge_atTop j] with k hk
    have hstay := hmap.iterate (k-j) hmem
    rw [←iterate_add_apply,Nat.sub_add_cancel hk] at hstay
    rw [Real.dist_eq,sub_zero,abs_of_nonneg infDist_nonneg]
    exact hn _ hstay

#print axioms LinearModel.trapping

end
end FeigenbaumSpatial
