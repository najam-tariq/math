import NT.StatisticsAndLearning.LeastAngleRegression.FamilyBranch
import NT.StatisticsAndLearning.LeastAngleRegression.GlobalSelect
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Monotone

namespace LastLasso

set_option maxHeartbeats 1600000

open Finset Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

abbrev NonnegPenalty := Ici (0:ℝ)
abbrev PathInput := FamilyPoint×NonnegPenalty

private def feasiblePatch (p : Signature) : Set PathInput :=
  {z | FamilyFeasible p z.1 z.2.1}

private theorem feasiblePatch_closed (p : Signature) : IsClosed (feasiblePatch p) :=
  (familyFeasible_closed p).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem patch_cover : ⋃ p,feasiblePatch p = (Set.univ : Set PathInput) := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨p,hp⟩ := family_exists (x:=z.1) z.2.2
  exact Set.mem_iUnion.mpr ⟨p,hp⟩

private def chooseFeasible (z : PathInput) : Signature :=
  Classical.choose (family_exists (x:=z.1) z.2.2)

private theorem chosenFeasible (z : PathInput) : FamilyFeasible (chooseFeasible z) z.1 z.2.1 :=
  Classical.choose_spec (family_exists (x:=z.1) z.2.2)

/-- The unique Lasso minimizer, with a continuous dependence on the full
design, response and penalty, obtained by gluing finitely many branches. -/
def pathCoeff (z : PathInput) : Four :=
  familyBranch (chooseFeasible z) z.1 z.2.1

theorem pathCoeff_kkt (z : PathInput) : KKT z.1.1.1 z.1.2 z.2.1 (pathCoeff z) :=
  familyFeasible_kkt (chosenFeasible z)

theorem pathCoeff_fit (z : PathInput) : IsLassoFit z.1.1.1 z.1.2 z.2.1 (pathCoeff z) :=
  familyFeasible_min (chosenFeasible z)

theorem pathCoeff_eq {p : Signature} {z : PathInput} (h : FamilyFeasible p z.1 z.2.1) :
    pathCoeff z=familyBranch p z.1 z.2.1 :=
  kkt_unique _ _ _ _ z.1.1.2 z.2.2 (familyFeasible_kkt h) _ (pathCoeff_fit z)

theorem pathCoeff_continuous : Continuous pathCoeff := by
  refine (locallyFinite_of_finite feasiblePatch).continuous patch_cover feasiblePatch_closed ?_
  intro p
  have hp : Continuous (fun z : PathInput => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hg := (familyBranch_continuous p).comp hp
  change Continuous (fun z : PathInput => familyBranch p z.1 z.2.1) at hg
  exact hg.continuousOn.congr (fun z hz => pathCoeff_eq (p:=p) (z:=z) hz)

def familySmall (x : FamilyPoint) : Set ℝ :=
  ⋃ p : Signature, {lam : ℝ | (mask p).card≤2 ∧ FamilyFeasible p x lam}

theorem familySmall_mem {x : FamilyPoint} {lam : ℝ} :
    lam∈familySmall x ↔ ∃ p : Signature, (mask p).card≤2 ∧ FamilyFeasible p x lam :=
  Set.mem_iUnion

private theorem familySmall_joint_closed :
    IsClosed {z : FamilyPoint×ℝ | z.2∈familySmall z.1} := by
  have he : {z : FamilyPoint×ℝ | z.2∈familySmall z.1} =
      ⋃ p : Signature,{z : FamilyPoint×ℝ | (mask p).card≤2} ∩
        {z : FamilyPoint×ℝ | FamilyFeasible p z.1 z.2} := by
    ext z
    simp [familySmall_mem]
  rw [he]
  refine isClosed_iUnion_of_finite (fun p => ?_)
  by_cases hm : (mask p).card≤2
  · have hh : {z : FamilyPoint×ℝ | (mask p).card≤2}=Set.univ := by ext z; simp [hm]
    rw [hh,univ_inter]
    exact familyFeasible_closed p
  · have hh : {z : FamilyPoint×ℝ | (mask p).card≤2}=∅ := by ext z; simp [hm]
    rw [hh,empty_inter]
    exact isClosed_empty

theorem familySmall_closed (x : FamilyPoint) : IsClosed (familySmall x) :=
  familySmall_joint_closed.preimage (continuous_const.prodMk continuous_id)

private theorem familySmall_nonempty (x : FamilyPoint) : (familySmall x).Nonempty := by
  let lam := cutoff (familyScores x)
  have h0 : 0≤lam := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hk : KKT x.1.1 x.2 lam 0 := by
    intro i
    rw [familyResidual_eq,gramFor_zero]
    have hi : |familyScores x i|≤lam :=
      Finset.single_le_sum (f:=fun j => |familyScores x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    simpa [KKTCoord] using hi
  have hh := (familyKkt_branch h0 hk).2
  exact ⟨lam,familySmall_mem.mpr ⟨signatureOf 0,by simp [signatureOf_mask,active],hh⟩⟩

private theorem familySmall_nonneg {x : FamilyPoint} {lam : ℝ} (h : lam∈familySmall x) : 0≤lam := by
  obtain ⟨p,_,hp⟩ := familySmall_mem.mp h
  exact hp.1

/-- Minimum penalty with support at most two, for every full-rank design. -/
def familyPenalty (x : FamilyPoint) : ℝ := sInf (familySmall x)

theorem familyPenalty_least (x : FamilyPoint) :
    IsLeast (familySmall x) (familyPenalty x) :=
  (familySmall_closed x).isLeast_csInf (familySmall_nonempty x) ⟨0,fun _ => familySmall_nonneg⟩

theorem familyPenalty_nonneg (x : FamilyPoint) : 0≤familyPenalty x :=
  familySmall_nonneg (familyPenalty_least x).1

theorem familyPenalty_sublevel_closed (a : ℝ) :
    IsClosed {x : FamilyPoint | familyPenalty x≤a} := by
  let C := Icc (0:ℝ) a
  letI : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set (FamilyPoint×C) := {z | z.2.1∈familySmall z.1}
  have hclosed : IsClosed S := familySmall_joint_closed.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have he : {x : FamilyPoint | familyPenalty x≤a} = Prod.fst '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,⟨familyPenalty x,⟨familyPenalty_nonneg x,hx⟩⟩),(familyPenalty_least x).1,rfl⟩
    · rintro ⟨⟨_,u⟩,hu,rfl⟩
      exact ((familyPenalty_least _).2 hu).trans u.2.2
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hclosed

theorem familyPenalty_measurable : Measurable familyPenalty :=
  measurable_of_Iic (fun a => (familyPenalty_sublevel_closed a).measurableSet)

def familySelected (x : FamilyPoint) : Four :=
  pathCoeff (x,⟨familyPenalty x,familyPenalty_nonneg x⟩)

theorem familySelected_measurable : Measurable familySelected := by
  unfold familySelected
  have hm : Measurable (fun z : FamilyPoint => (⟨familyPenalty z,familyPenalty_nonneg z⟩ : NonnegPenalty)) :=
    familyPenalty_measurable.subtype_mk
  exact pathCoeff_continuous.measurable.comp (measurable_id.prodMk hm)

theorem familySelected_fit (x : FamilyPoint) :
    IsLassoFit x.1.1 x.2 (familyPenalty x) (familySelected x) :=
  pathCoeff_fit (x,⟨familyPenalty x,familyPenalty_nonneg x⟩)

theorem familySelected_size_le (x : FamilyPoint) : modelSize (familySelected x)≤2 := by
  obtain ⟨p,hp,hf⟩ := familySmall_mem.mp (familyPenalty_least x).1
  unfold familySelected modelSize
  rw [pathCoeff_eq hf]
  exact (Finset.card_le_card (familyActive_subset _ _ _)).trans hp

theorem familySmall_of_fit {x : FamilyPoint} {lam : ℝ} {b : Four}
    (h0 : 0≤lam) (hb : IsLassoFit x.1.1 x.2 lam b) (hs : modelSize b≤2) :
    lam∈familySmall x :=
  familySmall_mem.mpr ⟨signatureOf b,by simpa [signatureOf_mask,modelSize] using hs,
    (familyKkt_branch h0 (minimizer_kkt_for _ _ _ _ hb)).2⟩

theorem familyPenalty_design (y : Five) : familyPenalty (atDesign y)=selectedPenalty (scores y) := by
  apply le_antisymm
  · apply (familyPenalty_least _).2
    exact familySmall_of_fit (x:=atDesign y) (selected_nonneg y) (selected_fit y) (selected_size_le y)
  · exact selected_minimal (y:=y) (familyPenalty_nonneg (atDesign y))
      (familySelected_fit (atDesign y)) (familySelected_size_le (atDesign y))

theorem familySelected_design (y : Five) : familySelected (atDesign y)=selectedCoefficients (scores y) := by
  have hh := familySelected_fit (atDesign y)
  rw [familyPenalty_design] at hh
  exact kkt_unique _ _ _ _ design_full_rank (selected_nonneg y)
    (minimizer_kkt _ _ _ (selected_fit y)) _ hh

/-- Strictly feasible support-two witnesses arbitrarily close above the
threshold give continuity of the minimum-penalty rule at that experiment. -/
theorem familyPenalty_continuousAt_of_strict {x : FamilyPoint}
    (h : ∀ u, familyPenalty x<u → ∃ p lam,
      (mask p).card≤2 ∧ lam<u ∧ FamilyStrict p x lam) :
    ContinuousAt familyPenalty x := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hh := (familyPenalty_sublevel_closed a).isOpen_compl.mem_nhds (not_le_of_gt ha)
    simpa only [Filter.Eventually, Set.compl_setOf, not_le] using hh
  · intro u hu
    obtain ⟨p,lam,hp,hlu,hst⟩ := h u hu
    have hopen : IsOpen {z : FamilyPoint | FamilyStrict p z lam} :=
      (familyStrict_open p).preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds hst] with z hz
    have hfe : lam∈familySmall z := familySmall_mem.mpr ⟨p,hp,familyStrict_feasible hz⟩
    exact ((familyPenalty_least z).2 hfe).trans_lt hlu

theorem familySelected_continuousAt_of_strict {x : FamilyPoint}
    (h : ∀ u, familyPenalty x<u → ∃ p lam,
      (mask p).card≤2 ∧ lam<u ∧ FamilyStrict p x lam) :
    ContinuousAt familySelected x := by
  have h₁ : ContinuousAt (fun z => (⟨familyPenalty z,familyPenalty_nonneg z⟩ : NonnegPenalty)) x :=
    tendsto_subtype_rng.mpr (familyPenalty_continuousAt_of_strict h).tendsto
  exact pathCoeff_continuous.continuousAt.comp (continuousAt_id.prodMk h₁)

#print axioms pathCoeff_continuous
#print axioms familyPenalty_measurable
#print axioms familySelected_continuousAt_of_strict

end
end LastLasso
