import NT.DiscreteGeometry.MixedPackings.PhysicalPeriodAction

open Set Matrix
open scoped Matrix Matrix.Norms.Elementwise
namespace TSStack
noncomputable section
open PeriodQuotient

namespace Stacking

/-- A physical contact inequality in the original stack coordinates.
The affine part moves the period lattice; every orbit gets its own
internal displacement. -/
def physicalContactOK (S : Stacking) (L : AddSubgroup LayerIndex) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) (q q' : LayerIndex) : Prop :=
  let Δ := S.basisCenter q'-S.basisCenter q
  distSq 0 Δ≤distSq 0 (linear4 (1+A) Δ+(v q'-v q))

def physicalContactsFeasible (S : Stacking) (L : AddSubgroup LayerIndex) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) : Prop :=
  (∀ q w (hw : w∈horizontalRoots),
    S.physicalContactOK L A v q (q+(basisCoordinates w (horizontalRoots_D3 hw),0))) ∧
  ∀ q : LayerIndex, ∀ z : (S.mark q.2).Step,
    S.physicalContactOK L A v q
      (q+(basisCoordinates ((S.mark q.2).stepAt z)
        ((S.mark q.2).steps_D3 ((S.mark q.2).stepAt_mem z)),1))

variable {L : AddSubgroup LayerIndex}

def quotientConfiguration (F : NormalForm L) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) :
    PeriodicCell.Configuration (Fin F.height) (HorizontalQuotient L) :=
  (A,fun i x => v (layerEquiv F (i,x)))

theorem realizedCell_contacts_of_physical (S : Stacking) (F : NormalForm L)
    [Nonempty (Fin F.height)] [Fintype (HorizontalQuotient L)] {A : Mat4}
    {v : (LayerIndex ⧸ L) → Point} (h : S.physicalContactsFeasible L A v) :
    ∀ e : (realizedCell S F).Edge,
      distSq 0 ((realizedCell S F).edgeBase e) ≤
        distSq 0 ((realizedCell S F).edgeBase e+
          (realizedCell S F).edgeChange e (quotientConfiguration F A v)) := by
  let P := realizedCell S F
  intro e
  rw [P.actualEdgeVector]
  cases e with
  | horizontal i x w hw =>
    induction x using Quotient.inductionOn with
    | h a =>
      let q : LayerIndex := (a,(i.val:ℤ))
      let hq : LayerIndex := (basisCoordinates w (horizontalRoots_D3 hw),0)
      have hsrc : layerEquiv F (i,(a:HorizontalQuotient L))=(q : LayerIndex ⧸ L) :=
        layerEquiv_mk F i a
      have htar : layerEquiv F (i,P.horizontalTarget (a:HorizontalQuotient L) w hw)=
          ((q+hq):LayerIndex ⧸ L) := by
        rw [realizedCell_horizontal_target S F,hsrc]
      have he := h.1 q w hw
      change distSq 0 (S.basisCenter (q+hq)-S.basisCenter q)≤
        distSq 0 (linear4 (1+A) (S.basisCenter (q+hq)-S.basisCenter q)+
          (v (↑(q+hq))-v (↑q))) at he
      rw [S.basisCenter_horizontal_delta q w (horizontalRoots_D3 hw)] at he
      change distSq 0 (asReal w,0)≤distSq 0 (linear4 (1+A) (asReal w,0)+
        (v (layerEquiv F (i,P.horizontalTarget (a:HorizontalQuotient L) w hw))-
          v (layerEquiv F (i,(a:HorizontalQuotient L)))))
      rwa [htar,hsrc]
  | upward i x z =>
    induction x using Quotient.inductionOn with
    | h a =>
      let q : LayerIndex := (a,(i.val:ℤ))
      let g := P.gap i
      let w := g.stepAt z
      let hq : LayerIndex := (basisCoordinates w (g.steps_D3 (g.stepAt_mem z)),1)
      have hsrc : layerEquiv F (i,(a:HorizontalQuotient L))=(q : LayerIndex ⧸ L) :=
        layerEquiv_mk F i a
      have htar : layerEquiv F (P.next i,P.upwardTarget i (a:HorizontalQuotient L) z)=
          ((q+hq):LayerIndex ⧸ L) := by
        rw [realizedCell_upward_target S F,hsrc]
      have he := h.2 q z
      change distSq 0 (S.basisCenter (q+hq)-S.basisCenter q)≤
        distSq 0 (linear4 (1+A) (S.basisCenter (q+hq)-S.basisCenter q)+
          (v (↑(q+hq))-v (↑q))) at he
      rw [S.basisCenter_upward_delta q w (g.steps_D3 (g.stepAt_mem z))] at he
      change distSq 0 (g.horizontalOffset w,g.height)≤
        distSq 0 (linear4 (1+A) (g.horizontalOffset w,g.height)+
          (v (layerEquiv F (P.next i,P.upwardTarget i (a:HorizontalQuotient L) z))-
            v (layerEquiv F (i,(a:HorizontalQuotient L)))))
      rwa [htar,hsrc]

/-- Rigidity for arbitrary finite-index periodic displacements in the
physical stack. The contact constraints use the actual centre
differences; the proof does not assume a rectangular supercell, a
symmetric affine strain, or a fixed particle. -/
theorem physicalPeriodic_isolation_mod_rigid (S : Stacking) (L : AddSubgroup LayerIndex)
    [Finite (LayerIndex ⧸ L)] :
    ∃ η>0, ∀ A : Mat4, ∀ v : (LayerIndex ⧸ L) → Point,
      ‖A‖<η → (∀ q, ‖v q‖<η) → |(1+A).det|≤1 →
      S.physicalContactsFeasible L A v →
      (1+A)ᵀ*(1+A)=1 ∧ ∃ t : Point, ∀ q, v q=t := by
  classical
  obtain ⟨F⟩ := normalForm_exists L
  letI : Finite (HorizontalQuotient L) := horizontalQuotient_finite L
  letI : Fintype (HorizontalQuotient L) := Fintype.ofFinite _
  let i₀ : Fin F.height := ⟨0,F.height_pos⟩
  letI : Nonempty (Fin F.height) := ⟨i₀⟩
  let P := realizedCell S F
  obtain ⟨η,hη,hiso⟩ := P.periodic_nonlinear_isolation_mod_rigid i₀ (0:HorizontalQuotient L)
  refine ⟨η,hη,?_⟩
  intro A v hA hv hD hC
  let u := quotientConfiguration F A v
  have hu : ‖u‖<η := by
    rw [Prod.norm_def,max_lt_iff]
    exact ⟨hA, (pi_norm_lt_iff hη).mpr fun i =>
      (pi_norm_lt_iff hη).mpr fun x => hv (layerEquiv F (i,x))⟩
  obtain ⟨ho,ht⟩ := hiso u hu hD (realizedCell_contacts_of_physical S F hC)
  refine ⟨ho,v (layerEquiv F (i₀,0)),?_⟩
  intro q
  obtain ⟨⟨i,x⟩,rfl⟩ := (layerEquiv F).surjective q
  exact ht i x

#print axioms realizedCell_contacts_of_physical
#print axioms physicalPeriodic_isolation_mod_rigid

end Stacking
end
end TSStack
