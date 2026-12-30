import NT.DynamicalSystems.AutonomousAttractor.ResponseProductDerivativeBounds
import NT.DynamicalSystems.AutonomousAttractor.RoofForwardLimit
import NT.DynamicalSystems.AutonomousAttractor.ClockMinimalSet

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

open ResponseTriangular

/-- Put the original base and the clock first and separate the response. -/
def sectionReorder : SectionState ≃ₜ ((Torus×UnitAddCircle)×ℝ) where
  toFun q := (((q.1.1,q.2.1),q.1.2),q.2.2)
  invFun q := ((q.1.1.1,q.1.2),(q.1.1.2,q.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.fst.prodMk continuous_snd.fst).prodMk
    continuous_fst.snd).prodMk continuous_snd.snd
  continuous_invFun := (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk
    (continuous_fst.fst.snd.prodMk continuous_snd)

def sectionBaseHomeomorph (p : Parameter) (β : ℝ) : (Torus×UnitAddCircle) ≃ₜ (Torus×UnitAddCircle) :=
  (baseReturn p).prodCongr (Homeomorph.addRight (β:UnitAddCircle))

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)

local notation "D" => sectionBaseHomeomorph p β
local notation "g" => responseChoiceOn i (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)

/-- The literal section return in the reordered coordinates. -/
theorem sectionReturn_reorder : Semiconj sectionReorder (sectionReturn p β i)
    (responseMap D (responseChoiceRho i) g) := fun _ => rfl

theorem section_discounted_graph_literal (q : Torus×UnitAddCircle) :
    responseGraph D (responseChoiceRho i) g q =
      responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd) q.1 := by
  have h : Semiconj Prod.fst (D).symm (baseReturn p).symm := fun _ => rfl
  unfold responseGraph
  congr 1
  funext n
  have he := h.iterate_right (n+1) q
  change responseChoiceRho i ^ n * responseChoiceOn i Prod.fst Prod.snd (((D).symm^[n+1]) q).1 =
    responseChoiceRho i ^ n * responseChoiceOn i Prod.fst Prod.snd (((baseReturn p).symm^[n+1]) q.1)
  rw [he]

/-- The invariant graph in the original section coordinates, using the
discounted response of the archived projective base itself. -/
def sectionGraphPoint (x : Torus×UnitAddCircle) : SectionState :=
  ((x.1.1,x.2),(x.1.2,responseGraph (baseReturn p) (responseChoiceRho i)
    (responseChoiceOn i Prod.fst Prod.snd) x.1))

def sectionGraph : Set SectionState := range (sectionGraphPoint p i)

theorem continuous_sectionGraphPoint : Continuous (sectionGraphPoint p i) := by
  have hg := responseGraph_continuous (baseReturn p) (responseChoiceRho_pos i).le
    (responseChoiceRho_lt_one i) (continuous_choice_force i)
    (responseChoiceOn_bound i Prod.fst Prod.snd)
  exact (continuous_fst.fst.prodMk continuous_snd).prodMk
    (continuous_fst.snd.prodMk (hg.comp continuous_fst))

theorem isCompact_sectionGraph : IsCompact (sectionGraph p i) :=
  isCompact_range (continuous_sectionGraphPoint p i)

theorem sectionGraph_full_forward_limit (hMin : ForwardMinimal
    (ClockMinimalSet.turn (baseReturn p) (β:UnitAddCircle))) (q : SectionState) :
    {x | MapClusterPt x atTop (fun n : ℕ => ((sectionReturn p β i)^[n]) q)} =
      sectionGraph p i := by
  let E := responseMap D (responseChoiceRho i) g
  have hg : Continuous (g : Torus×UnitAddCircle→ℝ) :=
    (continuous_choice_force i).comp (continuous_fst : Continuous (Prod.fst : Torus×UnitAddCircle→Torus))
  have hb (x : Torus×UnitAddCircle) : |g x|≤1 :=
    responseChoiceOn_bound (X := Torus) i Prod.fst Prod.snd x.1
  have hL := graph_is_full_forward_limit D (show ForwardMinimal (D : _→_) from hMin)
    (responseChoiceRho_pos i).le (responseChoiceRho_lt_one i) hg hb (sectionReorder q)
  have hTrans (x : Torus×UnitAddCircle) :
      sectionReorder (sectionGraphPoint p i x)=(x,responseGraph D (responseChoiceRho i) g x) := by
    rw [section_discounted_graph_literal p β i]
    rfl
  have hEq : sectionReorder ∘ (fun n : ℕ => ((sectionReturn p β i)^[n]) q) =
      (fun n : ℕ => (E^[n]) (sectionReorder q)) :=
    funext fun n => (sectionReturn_reorder p β i).iterate_right n q
  ext x
  constructor
  · intro hx
    have h := (show MapClusterPt x atTop (fun n : ℕ => ((sectionReturn p β i)^[n]) q) from hx)
      |>.continuousAt_comp sectionReorder.continuous.continuousAt
    rw [hEq] at h
    have hm : sectionReorder x∈range (fun a => (a,responseGraph D (responseChoiceRho i) g a)) := by
      rw [← hL]
      exact h
    obtain ⟨a,ha⟩ := hm
    exact ⟨a,sectionReorder.injective ((hTrans a).trans ha)⟩
  · rintro ⟨a,rfl⟩
    have hk : sectionReorder (sectionGraphPoint p i a)∈
        range (fun b => (b,responseGraph D (responseChoiceRho i) g b)) :=
      ⟨a,(hTrans a).symm⟩
    have h : MapClusterPt (sectionReorder (sectionGraphPoint p i a)) atTop
        (fun n : ℕ => (E^[n]) (sectionReorder q)) := by
      change sectionReorder (sectionGraphPoint p i a)∈{b | MapClusterPt b atTop
        (fun n : ℕ => (E^[n]) (sectionReorder q))}
      rw [hL]
      exact hk
    rw [← hEq] at h
    have hm := h.continuousAt_comp sectionReorder.symm.continuous.continuousAt
    simpa only [comp_assoc,Homeomorph.symm_comp_self,id_comp,Homeomorph.symm_apply_apply] using hm

variable {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) {B : ℝ} (hB : 0≤B)
  (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof Q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p β i hQ c hB hR
local notation "M" => RoofClock.RoofSpace (C)
local notation "F" => roofToProduct p β i hQ c hB hPulse hR
local notation "G" => productToRoof p β i hQ c hB hPulse hR
local notation "T" => productTime p β i hQ c hB hPulse hR

def responseProductHomeomorph : M ≃ₜ ProductPhaseSpace := by
  letI := productPhaseChartedSpace
  letI := responseRoofChartedSpace p β i hQ c (fun x => roof_mem_of_close hB (hR x))
  exact (responseProductDiffeomorph p β i hQ c hB hPulse hR).toHomeomorph

theorem productRoof_upper (x : SectionState) : (C).roof x≤3/2 := by
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective x.1.2
  change circleRoof Q c x.1.2≤3/2
  rw [← hs,circleRoof_coe]
  exact (roof_mem_of_close hB (hR s)).2

/-- The suspended invariant graph transported to the prescribed product. -/
def productAttractor : Set ProductPhaseSpace := F '' (C).suspendedSet (sectionGraph p i)

theorem isCompact_productAttractor :
    IsCompact (productAttractor p β i hQ c hB hPulse hR) := by
  apply IsCompact.image _ (responseProductHomeomorph p β i hQ c hB hPulse hR).continuous
  exact (C).isCompact_suspendedSet (responseRoof_topologicalData p β i hQ c _)
    (isCompact_sectionGraph p i) (fun x _ => productRoof_upper p β i hQ c hB hR x)

theorem responseRoof_forwardLimit (hMin : ForwardMinimal
    (ClockMinimalSet.turn (baseReturn p) (β:UnitAddCircle))) (z : M) :
    {x | MapClusterPt x atTop (fun t : ℝ => (C).topologicalTime t z)} =
      (C).suspendedSet (sectionGraph p i) := by
  obtain ⟨q,hq⟩ := reduceSection_openQuotient.surjective z.val.1
  let U := |q.2.2|+(1-responseChoiceRho i)⁻¹
  let K : Set SectionState := (univ ×ˢ (univ ×ˢ Icc (-U) U))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  have hOrbit (n : ℕ) : (C).iterate (n:ℤ) z.val.1∈K := by
    rw [← hq,responseClock_iterate_nat,← sectionOrbit_projects]
    exact ⟨mem_univ _,mem_univ _,abs_le.mp (sectionOrbit_response_bounded p β i q n)⟩
  have hLimit : {x | MapClusterPt x atTop (fun n : ℕ => (C).iterate (n:ℤ) z.val.1)} =
      sectionGraph p i := by
    simp only [responseClock_iterate_nat]
    exact sectionGraph_full_forward_limit p β i hMin z.val.1
  exact (C).forwardLimit_eq_suspendedSet (responseRoof_topologicalData p β i hQ c _)
    (productRoof_upper p β i hQ c hB hR) z hK hOrbit hLimit

/-- Every point of the prescribed product has exactly the same full
forward limit set in physical time, under the selected base minimality. -/
theorem productAttractor_full_forward_limit (hMin : ForwardMinimal
    (ClockMinimalSet.turn (baseReturn p) (β:UnitAddCircle))) (z : ProductPhaseSpace) :
    {x | MapClusterPt x atTop (fun t : ℝ => T t z)} =
      productAttractor p β i hQ c hB hPulse hR := by
  let E := responseProductHomeomorph p β i hQ c hB hPulse hR
  let a (t : ℝ) := (C).topologicalTime t (G z)
  let b (t : ℝ) := T t z
  have hb : E ∘ a=b := rfl
  have ha : E.symm ∘ b=a := by
    rw [← hb,← comp_assoc,Homeomorph.symm_comp_self,id_comp]
  have hLimit := responseRoof_forwardLimit p β i hQ c hB hR hMin (G z)
  ext x
  change MapClusterPt x atTop b ↔ x ∈ E '' (C).suspendedSet (sectionGraph p i)
  constructor
  · intro hx
    have h := hx.continuousAt_comp E.symm.continuous.continuousAt
    rw [ha] at h
    refine ⟨E.symm x,?_,E.apply_symm_apply x⟩
    rw [← hLimit]
    exact h
  · rintro ⟨y,hy,rfl⟩
    have h : MapClusterPt y atTop a := by
      change y∈{x | MapClusterPt x atTop (fun t : ℝ => (C).topologicalTime t (G z))}
      rwa [hLimit]
    have hm := h.continuousAt_comp E.continuous.continuousAt
    rwa [hb] at hm

#print axioms sectionGraph_full_forward_limit
#print axioms isCompact_productAttractor
#print axioms productAttractor_full_forward_limit

end
end AutonomousStrange.BaseProjective
