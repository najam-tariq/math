import NT.DiscreteGeometry.MixedPackings.PhysicalPeriodicRigidity
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Ring.Periodic

open scoped Matrix Matrix.Norms.Elementwise
namespace TSStack
noncomputable section
open PeriodQuotient

/-- The translations of the FCC basis and complete copies of a word
of length m. The vertical copy carries the accumulated real shift. -/
def wordPeriodLattice (m : ℕ) : AddSubgroup LayerIndex :=
  (AddSubgroup.zmultiples (m:ℤ)).comap (AddMonoidHom.snd Z3 ℤ)

lemma mem_wordPeriodLattice (m : ℕ) (q : LayerIndex) :
    q∈wordPeriodLattice m ↔ (m:ℤ) ∣ q.2 := Int.mem_zmultiples_iff

lemma wordPeriodLattice_mark (S : Stacking) (m : ℕ)
    (h : Function.Periodic S.mark (m:ℤ)) (q : LayerIndex)
    (hq : q∈wordPeriodLattice m) : Function.Periodic S.mark q.2 := by
  obtain ⟨k,hk⟩ := (mem_wordPeriodLattice m q).mp hq
  rw [hk,mul_comm]
  exact h.int_mul k

lemma wordPeriodLattice_horizontal (m : ℕ) :
    horizontalSubgroup (wordPeriodLattice m)=⊤ := by
  ext x
  rw [mem_horizontalSubgroup,mem_wordPeriodLattice]
  simp

lemma wordPeriodLattice_finite (m : ℕ) (hm : 0 < m) :
    Finite (LayerIndex ⧸ wordPeriodLattice m) := by
  let F : NormalForm (wordPeriodLattice m) :=
    ⟨m,hm,0,(mem_wordPeriodLattice m _).mpr dvd_rfl,
      fun q hq => (mem_wordPeriodLattice m q).mp hq⟩
  letI : Finite (HorizontalQuotient (wordPeriodLattice m)) := by
    change Finite (Z3 ⧸ horizontalSubgroup (wordPeriodLattice m))
    rw [wordPeriodLattice_horizontal]
    infer_instance
  exact Finite.of_equiv _ (layerEquiv F)

lemma finiteWordSupercell (m : ℕ) (hm : 0 < m) (L : AddSubgroup LayerIndex)
    (hL : L≤wordPeriodLattice m) [L.IsFiniteRelIndex (wordPeriodLattice m)] :
    Finite (LayerIndex ⧸ L) := by
  letI : Finite (LayerIndex ⧸ wordPeriodLattice m) := wordPeriodLattice_finite m hm
  have hW : (wordPeriodLattice m).index≠0 := AddSubgroup.index_ne_zero_of_finite
  have hR : L.relIndex (wordPeriodLattice m)≠0 := AddSubgroup.relIndex_ne_zero
  apply AddSubgroup.index_ne_zero_iff_finite.mp
  rw [← AddSubgroup.relIndex_mul_index hL]
  exact mul_ne_zero hR hW

/-- Every finite-index sublattice of the period lattice of a
repeated word is locally isolated modulo rigid motion, in the
actual sphere-centre constraints. No rectangular-cell hypothesis
or first-order-only restriction is imposed. -/
theorem Stacking.periodicWord_supercell_isolation (S : Stacking) (m : ℕ) (hm : 0 < m)
    (hmark : Function.Periodic S.mark (m:ℤ)) (L : AddSubgroup LayerIndex)
    (hL : L≤wordPeriodLattice m) [L.IsFiniteRelIndex (wordPeriodLattice m)] :
    let hper : ∀ q∈L, Function.Periodic S.mark q.2 :=
      fun q hq => wordPeriodLattice_mark S m hmark q (hL hq)
    Function.Injective (S.physicalPeriods L hper) ∧
      (∀ p q : LayerIndex, (p:LayerIndex ⧸ L)=q ↔
        ∃ z : L, S.basisCenter p=S.basisCenter q+S.physicalPeriods L hper z) ∧
      ∃ η>0, ∀ A : Mat4, ∀ v : (LayerIndex ⧸ L) → Point,
        ‖A‖<η → (∀ q, ‖v q‖<η) → |(1+A).det|≤1 →
        S.physicalContactsFeasible L A v →
        (1+A)ᵀ*(1+A)=1 ∧ ∃ t : Point, ∀ q, v q=t := by
  letI : Finite (LayerIndex ⧸ L) := finiteWordSupercell m hm L hL
  let hper : ∀ q∈L, Function.Periodic S.mark q.2 :=
    fun q hq => wordPeriodLattice_mark S m hmark q (hL hq)
  exact ⟨S.physicalPeriods_injective L hper,S.quotient_eq_iff_physicalPeriods L hper,
    S.physicalPeriodic_isolation_mod_rigid L⟩

#print axioms Stacking.periodicWord_supercell_isolation

end
end TSStack
