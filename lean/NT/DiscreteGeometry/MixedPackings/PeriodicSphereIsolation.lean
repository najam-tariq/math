import NT.DiscreteGeometry.MixedPackings.PeriodicWordIsolation

open Set Matrix
open scoped Matrix Matrix.Norms.Elementwise
namespace TSStack
noncomputable section
open PeriodQuotient

namespace Stacking

/-- The deformed physical centre. Its period-lattice affine part
and its internal displacement have independent variables. -/
def deformedCenter (S : Stacking) (L : AddSubgroup LayerIndex) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) (q : LayerIndex) : Point :=
  linear4 (1+A) (S.basisCenter q)+v q

def physicalPackingFeasible (S : Stacking) (L : AddSubgroup LayerIndex) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) : Prop :=
  ∀ q q' : LayerIndex, q≠q' →
    2≤distSq (S.deformedCenter L A v q) (S.deformedCenter L A v q')

lemma distSq_as_difference (p q : Point) : distSq p q=distSq 0 (q-p) := by
  simp only [distSq,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero]

lemma deformedCenter_delta (S : Stacking) (L : AddSubgroup LayerIndex) (A : Mat4)
    (v : (LayerIndex ⧸ L) → Point) (q q' : LayerIndex) :
    S.deformedCenter L A v q'-S.deformedCenter L A v q=
      linear4 (1+A) (S.basisCenter q'-S.basisCenter q)+(v q'-v q) := by
  unfold deformedCenter
  rw [linear4_sub_point]
  abel

lemma physicalContactOK_of_packing (S : Stacking) (L : AddSubgroup LayerIndex) {A : Mat4}
    {v : (LayerIndex ⧸ L) → Point} (h : S.physicalPackingFeasible L A v)
    {q q' : LayerIndex} (hΔ : distSq 0 (S.basisCenter q'-S.basisCenter q)=2) :
    S.physicalContactOK L A v q q' := by
  have hne : q≠q' := by
    intro he
    subst q'
    rw [sub_self] at hΔ
    norm_num [distSq,sqr] at hΔ
  have hc := h q q' hne
  rw [distSq_as_difference,S.deformedCenter_delta] at hc
  dsimp only [physicalContactOK]
  rw [hΔ]
  exact hc

theorem physicalContactsFeasible_of_packing (S : Stacking) (L : AddSubgroup LayerIndex)
    {A : Mat4} {v : (LayerIndex ⧸ L) → Point} (h : S.physicalPackingFeasible L A v) :
    S.physicalContactsFeasible L A v := by
  constructor
  · intro q w hw
    apply S.physicalContactOK_of_packing L h
    rw [S.basisCenter_horizontal_delta q w (horizontalRoots_D3 hw)]
    simp only [distSq,Prod.fst_zero,Prod.snd_zero,sub_zero,zero_pow (by decide : 2≠0),add_zero,sqr_cast,
      (horizontalRoots_exact w).mp hw]
    norm_num
  · intro q z
    let g := S.mark q.2
    let w := g.stepAt z
    have hw : w∈g.steps := g.stepAt_mem z
    apply S.physicalContactOK_of_packing L h
    rw [S.basisCenter_upward_delta q w (g.steps_D3 hw)]
    simp only [distSq,Prod.fst_zero,Prod.snd_zero,sub_zero]
    exact (g.adjacent_distance w (g.steps_D3 hw)).2.mpr hw

/-- The actual hard-sphere packing in every finite-index supercell
of every repeated word is locally strictly jammed modulo rigid
motions. The test allows arbitrary nearby affine strain and every
site in the supercell to relax. -/
theorem periodicWord_hardSphere_isolation (S : Stacking) (m : ℕ) (hm : 0 < m)
    (hmark : Function.Periodic S.mark (m:ℤ)) (L : AddSubgroup LayerIndex)
    (hL : L≤wordPeriodLattice m) [L.IsFiniteRelIndex (wordPeriodLattice m)] :
    ∃ η>0, ∀ A : Mat4, ∀ v : (LayerIndex ⧸ L) → Point,
      ‖A‖<η → (∀ q, ‖v q‖<η) → |(1+A).det|≤1 →
      S.physicalPackingFeasible L A v →
      (1+A)ᵀ*(1+A)=1 ∧ ∃ t : Point, ∀ q, v q=t := by
  obtain ⟨_,_,η,hη,hiso⟩ := S.periodicWord_supercell_isolation m hm hmark L hL
  exact ⟨η,hη,fun A v hA hv hd h => hiso A v hA hv hd (S.physicalContactsFeasible_of_packing L h)⟩

#print axioms periodicWord_hardSphere_isolation

end Stacking
end
end TSStack
