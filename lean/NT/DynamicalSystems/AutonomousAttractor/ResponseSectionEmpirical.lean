import NT.DynamicalSystems.AutonomousAttractor.ResponseProductTimeAverages
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem sectionReorder_dist (x y : SectionState) :
    dist (sectionReorder x) (sectionReorder y)=dist x y := by
  change dist ((((x.1.1,x.2.1),x.1.2),x.2.2) : (Torus×UnitAddCircle)×ℝ)
    (((y.1.1,y.2.1),y.1.2),y.2.2) = dist x y
  simp only [Prod.dist_eq]
  ac_rfl

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)

local notation "ψ" => responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)
local notation "D" => sectionBaseHomeomorph p β
local notation "forcing" => responseChoiceOn i (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)
local notation "E" => sectionReturn p β i

def sectionBaseRead (q : SectionState) : Torus×UnitAddCircle := (sectionReorder q).1

theorem sectionBaseRead_iterate (q : SectionState) (n : ℕ) :
    sectionBaseRead ((E^[n]) q) = (D^[n]) (sectionBaseRead q) := by
  have h := congrArg Prod.fst ((sectionReturn_reorder p β i).iterate_right n q)
  exact h.trans (responseMap_iterate_base D (responseChoiceRho i) forcing (sectionReorder q) n)

theorem sectionGraph_distance_defect (q : SectionState) :
    dist q (sectionGraphPoint p i (sectionBaseRead q))=
      |q.2.2-ψ (sectionBaseRead q).1| := by
  rw [← sectionReorder_dist,Prod.dist_eq]
  change max (dist (sectionBaseRead q) (sectionBaseRead q)) (dist q.2.2 (ψ (sectionBaseRead q).1))=_
  rw [dist_self,max_eq_right dist_nonneg,Real.dist_eq]

/-- Each section trajectory approaches the invariant response graph at
its own base coordinates. No base minimality is needed for this estimate. -/
theorem section_iterates_approach_graph (q : SectionState) :
    Tendsto (fun n : ℕ =>
      dist ((E^[n]) q) (sectionGraphPoint p i (sectionBaseRead ((E^[n]) q)))) atTop (𝓝 0) := by
  have hb (b : Torus×UnitAddCircle) : |forcing b|≤1 :=
    responseChoiceOn_bound (X := Torus) i Prod.fst Prod.snd b.1
  have h := response_defect_tendsto_zero D (responseChoiceRho_pos i).le (responseChoiceRho_lt_one i)
    forcing hb (sectionReorder q)
  have h' := h.abs
  rw [abs_zero] at h'
  apply h'.congr
  intro n
  rw [sectionGraph_distance_defect]
  rw [← (sectionReturn_reorder p β i).iterate_right n q,section_discounted_graph_literal]
  rfl

theorem sectionBaseHomeomorph_iterate (q : Torus×UnitAddCircle) (n : ℕ) :
    (D^[n]) q=(((baseReturn p)^[n]) q.1,q.2+n • (β:UnitAddCircle)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    change (baseReturn p (((baseReturn p)^[n]) q.1),q.2+n • (β:UnitAddCircle)+(β:UnitAddCircle))=_
    rw [succ_nsmul,add_assoc]

/-- Asymptotic tracking of two original projective orbits at the same
clock phase gives tracking for the full response iterates. -/
theorem section_iterates_track_graph_orbit (q : SectionState) (a : Torus×UnitAddCircle)
    (hClock : (sectionBaseRead q).2=a.2)
    (hTor : Tendsto (fun n : ℕ =>
      dist (((baseReturn p)^[n]) (sectionBaseRead q).1) (((baseReturn p)^[n]) a.1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => dist ((E^[n]) q) (sectionGraphPoint p i ((D^[n]) a))) atTop (𝓝 0) := by
  let u (n : ℕ) := (E^[n]) q
  let x (n : ℕ) := sectionBaseRead (u n)
  let y (n : ℕ) := (D^[n]) a
  have hb : Tendsto (fun n : ℕ => dist (x n) (y n)) atTop (𝓝 0) := by
    apply hTor.congr
    intro n
    dsimp only [x,y,u]
    rw [sectionBaseRead_iterate,sectionBaseHomeomorph_iterate,sectionBaseHomeomorph_iterate,hClock]
    simp only [Prod.dist_eq,dist_self]
    rw [max_eq_left (dist_nonneg.trans (le_max_left _ _))]
  have hc : UniformContinuous (sectionGraphPoint p i) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_sectionGraphPoint p i)
  have hGraph : Tendsto (fun n : ℕ => dist (sectionGraphPoint p i (x n))
      (sectionGraphPoint p i (y n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuous_iff.mp hc ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hb δ hδ)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at hn ⊢
    exact hδ' hn
  have ht := (section_iterates_approach_graph p β i q).add hGraph
  rw [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  exact Eventually.of_forall fun n => dist_triangle (u n) (sectionGraphPoint p i (x n))
    (sectionGraphPoint p i (y n))

/-- A continuous real observable has identical Cesàro limits on two
asymptotic section sequences if the comparison sequence lies in a compact
set and both sequences are contained in a common compact set. -/
theorem section_cesaro_of_tracking {f : SectionState→ℝ} (hf : Continuous f)
    {K : Set SectionState} (hK : IsCompact K) {u v : ℕ→SectionState}
    (hu : ∀ᶠ n in atTop, u n∈K) (hv : ∀ᶠ n in atTop, v n∈K)
    (hTrack : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0))
    {m : ℝ} (h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (v j))/(n:ℝ)) atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (u j))/(n:ℝ)) atTop (𝓝 m) := by
  have huc := hK.uniformContinuousOn_of_continuous hf.continuousOn
  have hD : Tendsto (fun n => f (u n)-f (v n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hD⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [hu,hv,Metric.tendsto_nhds.mp hTrack δ hδ] with n hun hvn hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at hn
    rw [Real.dist_eq,sub_zero]
    exact hD _ hun _ hvn hn
  have hs := h.add hD.cesaro
  rw [add_zero] at hs
  refine hs.congr fun n => ?_
  rw [Finset.sum_sub_distrib]
  ring

theorem isCompact_section_response_band (R : ℝ) :
    IsCompact ((univ ×ˢ (univ ×ˢ Icc (-R) R)) : Set SectionState) :=
  isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)

/-- The exact section trajectory is compactly confined and hence has
the same continuous empirical averages as its tracked graph orbit. -/
theorem section_cesaro_of_graph_tracking (q : SectionState) (a : Torus×UnitAddCircle)
    (hClock : (sectionBaseRead q).2=a.2)
    (hTor : Tendsto (fun n : ℕ =>
      dist (((baseReturn p)^[n]) (sectionBaseRead q).1) (((baseReturn p)^[n]) a.1)) atTop (𝓝 0))
    (f : SectionState→ℝ) (hf : Continuous f) {m : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f (sectionGraphPoint p i ((D^[j]) a)))/(n:ℝ))
      atTop (𝓝 m)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f ((E^[j]) q))/(n:ℝ)) atTop (𝓝 m) := by
  obtain ⟨r,hr⟩ := reduceSection_openQuotient.surjective q
  have hResp : IsCompact (range (fun a : Torus×UnitAddCircle => (sectionGraphPoint p i a).2.2)) :=
    isCompact_range ((continuous_sectionGraphPoint p i).snd.snd)
  obtain ⟨M,hM⟩ := hResp.isBounded.exists_norm_le
  let R := max (|r.2.2|+(1-responseChoiceRho i)⁻¹) M
  let K : Set SectionState := univ ×ˢ (univ ×ˢ Icc (-R) R)
  have hu : ∀ n : ℕ, (E^[n]) q∈K := by
    intro n
    rw [← hr,← sectionOrbit_projects]
    exact ⟨mem_univ _,mem_univ _,abs_le.mp ((sectionOrbit_response_bounded p β i r n).trans (le_max_left _ _))⟩
  have hv : ∀ n : ℕ, sectionGraphPoint p i ((D^[n]) a)∈K := by
    intro n
    refine ⟨mem_univ _,mem_univ _,abs_le.mp (?_ : |(sectionGraphPoint p i ((D^[n]) a)).2.2| ≤ R)⟩
    rw [← Real.norm_eq_abs]
    exact (hM _ (mem_range_self _)).trans (le_max_right _ _)
  exact section_cesaro_of_tracking hf (isCompact_section_response_band R)
    (Eventually.of_forall hu) (Eventually.of_forall hv) (section_iterates_track_graph_orbit p β i q a hClock hTor) h

#print axioms section_iterates_approach_graph
#print axioms section_iterates_track_graph_orbit
#print axioms section_cesaro_of_graph_tracking

end
end AutonomousStrange.BaseProjective
