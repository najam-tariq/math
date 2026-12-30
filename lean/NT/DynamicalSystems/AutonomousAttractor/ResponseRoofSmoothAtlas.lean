import NT.DynamicalSystems.AutonomousAttractor.ResponseRoofSmoothBranches
import Mathlib.Geometry.Manifold.IsManifold.Basic

namespace AutonomousStrange.BaseProjective

open Function Filter Set Topology
open scoped Topology Manifold
noncomputable section

open ResponseTriangular

def reduceClockAddHom : VT →+ (SectionState × ℝ) where
  toFun := reduceClock
  map_zero' := by simp [reduceClock,reduceSection,AddCircle.coe_zero]
  map_add' x y := by
    simp [reduceClock,reduceSection,AddCircle.coe_add]

/-- A difference between two real representatives of the same base and
height is a deck translation of the real coordinate projection. -/
theorem reduceClock_translate_same {x y : VT} (h : reduceClock x=reduceClock y) (z : VT) :
    reduceClock (z+(y-x))=reduceClock z := by
  change reduceClockAddHom (z+(y-x))=reduceClockAddHom z
  have he : reduceClockAddHom x=reduceClockAddHom y := h
  rw [map_add,map_sub,he,sub_self,add_zero]

variable (p : Parameter) (β : ℝ) (i : SmoothResponseChoice)
  {Q : ℕ→ℕ} (hQ : StrictMono Q) (c : ℝ) (hRoof : ∀ x, cosineRoof Q c x ∈ Icc (1/2:ℝ) (3/2))

local notation "C" => responseRoofClock p β i hQ c hRoof
local notation "M" => RoofClock.RoofSpace (C)
local notation "P" => signedProjection p β i hQ c hRoof
local notation "E" => signedChartInv p β i hQ c hRoof

/-- The coordinate change near an overlap point is a single smooth
signed return lift, adjusted by a real deck translation. -/
theorem signed_transition_contDiffAt (b x : VT) (hx : P x∈(E b).target) :
    ContDiffAt ℝ chartSmoothOrder (fun z => (E b).symm (P z)) x := by
  let y := (E b).symm (P x)
  have hy : y∈(E b).source := (E b).map_target hx
  have hxy : P y=P x := (E b).right_inv hx
  have hNorm : (C).normalize (reduceClock x)=(C).normalize (reduceClock y) := hxy.symm
  obtain ⟨n,hn⟩ := ((C).normalize_eq_iff_branch (reduceClock x) (reduceClock y)).mp hNorm
  obtain ⟨F,hF,hRep⟩ := responseClock_branch_has_smoothLift p β i hQ c hRoof n x
  have hFx : reduceClock (F x)=reduceClock y := hRep.self_of_nhds.trans hn
  let G (v : VT) := F v+(y-F x)
  have hG : ContDiffAt ℝ chartSmoothOrder G x := hF.add contDiffAt_const
  have hGx : G x=y := by
    unfold G
    abel
  have hNear : ∀ᶠ v : VT in 𝓝 x, G v∈(E b).source :=
    hG.continuousAt.eventually_mem ((E b).open_source.mem_nhds (hGx.symm ▸ hy))
  have hProj : ∀ᶠ v : VT in 𝓝 x, P (G v)=P v := by
    filter_upwards [hRep] with v hv
    change (C).normalize (reduceClock (F v+(y-F x)))=(C).normalize (reduceClock v)
    rw [reduceClock_translate_same hFx,hv]
    exact (((C).normalize_eq_iff_branch (reduceClock v) ((C).branch 0 n (reduceClock v))).mpr
      ⟨n,rfl⟩).symm
  apply hG.congr_of_eventuallyEq
  filter_upwards [hNear,hProj] with v hv he
  rw [← he]
  exact (E b).left_inv hv

theorem signed_transition_contDiffOn (a b : VT) :
    ContDiffOn ℝ chartSmoothOrder (fun z => (E b).symm (E a z))
      ((E a).trans (E b).symm).source := by
  intro x hx
  have hm : P x∈(E b).target := hx.2
  exact (signed_transition_contDiffAt p β i hQ c hRoof b x hm).contDiffWithinAt

/-- The checked atlas is smooth on the abstract response suspension. -/
theorem responseRoof_isManifold :
    letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
    IsManifold (𝓘(ℝ, VT)) chartSmoothOrder M := by
  letI : ChartedSpace VT M := responseRoofChartedSpace p β i hQ c hRoof
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e∈range (fun v => (E v).symm) at he
  change e'∈range (fun v => (E v).symm) at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,preimage_id_eq,
    range_id,inter_univ,id_comp,comp_id,OpenPartialHomeomorph.symm_symm] using
    signed_transition_contDiffOn p β i hQ c hRoof a b

#print axioms reduceClock_translate_same
#print axioms signed_transition_contDiffAt
#print axioms signed_transition_contDiffOn
#print axioms responseRoof_isManifold

end
end AutonomousStrange.BaseProjective
