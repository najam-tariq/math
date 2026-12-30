import NT.DiscreteGeometry.MixedPackings.PeriodicSphereIsolation
import NT.DiscreteGeometry.MixedPackings.DecayingContactLimits
import Mathlib.Data.ZMod.QuotientGroup

open Set Matrix
open scoped Matrix Matrix.Norms.Elementwise

namespace TSStack
noncomputable section

/-- Repeat the marked gaps from the slab beginning at i. -/
def Stacking.repeatSlab (S : Stacking) (i : ℤ) (m : ℕ) : Stacking :=
  ⟨fun j => S.mark (i+j%(m:ℤ)),S.horizontal i,S.vertical i⟩

theorem Stacking.repeatSlab_periodic (S : Stacking) (i : ℤ) (m : ℕ) :
    Function.Periodic (S.repeatSlab i m).mark (m:ℤ) := by
  intro j
  change S.mark (i+(j+(m:ℤ))%(m:ℤ)) = S.mark (i+j%(m:ℤ))
  simp

/-- Actual nonoverlap only between centers in a closed finite slab.
The interior displacements and affine strain are unrestricted, apart
from the separately stated horizontal periodicity and end conditions. -/
def Stacking.slabPackingFeasible (S : Stacking) (i : ℤ) (m : ℕ)
    (F : Mat4) (u : LayerIndex → Point) : Prop :=
  ∀ p q : LayerIndex, p.2 ∈ Icc i (i+(m:ℤ)) → q.2 ∈ Icc i (i+(m:ℤ)) →
    p ≠ q → 2 ≤ distSq (S.affineCenter F u p) (S.affineCenter F u q)

private def slabWrap (i : ℤ) (m : ℕ) (q : LayerIndex) : LayerIndex :=
  (q.1,i+q.2%(m:ℤ))

private theorem slabWrap_in_slab (i : ℤ) {m : ℕ} (hm : 0 < m) (q : LayerIndex) :
    (slabWrap i m q).2 ∈ Icc i (i+(m:ℤ)) := by
  have hm' : (0:ℤ) < (m:ℤ) := by exact_mod_cast hm
  have h0 := Int.emod_nonneg q.2 hm'.ne'
  have h1 := Int.emod_lt_of_pos q.2 hm'
  exact ⟨by change i ≤ i+q.2%(m:ℤ); omega,by change i+q.2%(m:ℤ) ≤ i+(m:ℤ); omega⟩

private theorem slabWrap_horizontal (i : ℤ) (m : ℕ) (q : LayerIndex) (a : Z3) :
    slabWrap i m (q+(a,0)) = slabWrap i m q+(a,0) := by
  apply Prod.ext
  · rfl
  · change i+(q.2+0)%(m:ℤ) = (i+q.2%(m:ℤ))+0
    simp

private theorem slabWrap_upward_value (i : ℤ) {m : ℕ} (hm : 0 < m)
    (u : LayerIndex → Point) (hbot : ∀ z : Z3, u (z,i)=0)
    (htop : ∀ z : Z3, u (z,i+(m:ℤ))=0) (q : LayerIndex) (a : Z3) :
    u (slabWrap i m (q+(a,1))) = u (slabWrap i m q+(a,1)) := by
  have hm' : (0:ℤ) < (m:ℤ) := by exact_mod_cast hm
  have hz := Int.emod_nonneg q.2 hm'.ne'
  have hl := Int.emod_lt_of_pos q.2 hm'
  have hmod : (q.2+1)%(m:ℤ) = (q.2%(m:ℤ)+1)%(m:ℤ) := by
    rw [Int.add_emod q.2 1,Int.add_emod (q.2%(m:ℤ)) 1,Int.emod_emod]
  change u (q.1+a,i+(q.2+1)%(m:ℤ)) = u (q.1+a,i+q.2%(m:ℤ)+1)
  rw [hmod,add_assoc i]
  by_cases h : q.2%(m:ℤ)+1=(m:ℤ)
  · rw [h,Int.emod_self,add_zero,hbot,htop]
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]

private def slabPeriodLattice (H : AddSubgroup Z3) (m : ℕ) : AddSubgroup LayerIndex :=
  H.prod (AddSubgroup.zmultiples (m:ℤ))

private def slabGlue (H : AddSubgroup Z3) (i : ℤ) {m : ℕ} (hm : 0 < m)
    (u : LayerIndex → Point)
    (hH : ∀ a ∈ H, ∀ p : LayerIndex, p.2 ∈ Icc i (i+(m:ℤ)) → u (p+(a,0))=u p) :
    (LayerIndex ⧸ slabPeriodLattice H m) → Point :=
  Quotient.lift (fun q => u (slabWrap i m q)) (by
    intro p q he
    have hs := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound he)
    change p.1-q.1∈H ∧ p.2-q.2∈AddSubgroup.zmultiples (m:ℤ) at hs
    have hv : p.2%(m:ℤ)=q.2%(m:ℤ) := by
      apply Int.modEq_iff_dvd.mpr
      exact dvd_neg.mpr (Int.mem_zmultiples_iff.mp hs.2) |>.trans (dvd_of_eq (by ring))
    have h := hH (p.1-q.1) hs.1 (slabWrap i m q) (slabWrap_in_slab i hm q)
    have heq : slabWrap i m q+(p.1-q.1,0) = slabWrap i m p := by
      apply Prod.ext
      · change q.1+(p.1-q.1)=p.1
        abel
      · change i+q.2%(m:ℤ)+0=i+p.2%(m:ℤ)
        rw [add_zero,hv]
    rwa [heq] at h)

private theorem slabGlue_mk (H : AddSubgroup Z3) (i : ℤ) {m : ℕ} (hm : 0 < m)
    (u : LayerIndex → Point)
    (hH : ∀ a ∈ H, ∀ p : LayerIndex, p.2 ∈ Icc i (i+(m:ℤ)) → u (p+(a,0))=u p)
    (q : LayerIndex) : slabGlue H i hm u hH q = u (slabWrap i m q) := rfl

private theorem Stacking.slabContactOK (S : Stacking) (i : ℤ) (m : ℕ) (F : Mat4)
    (u : LayerIndex → Point) (hfeas : S.slabPackingFeasible i m F u)
    (p q : LayerIndex) (hp : p.2∈Icc i (i+(m:ℤ))) (hq : q.2∈Icc i (i+(m:ℤ)))
    (hΔ : distSq 0 (S.basisCenter q-S.basisCenter p)=2) :
    2≤distSq 0 (linear4 F (S.basisCenter q-S.basisCenter p)+(u q-u p)) := by
  have hn : p≠q := by
    intro he
    subst q
    norm_num [distSq,sqr] at hΔ
  have h := hfeas p q hp hq hn
  rw [distSq_as_difference] at h
  unfold affineCenter at h
  convert h using 1
  rw [linear4_sub_point]
  abel

/-- A finite slab with affine end layers is locally isolated modulo a
common isometry. The proof repeats its displacement through the word
seam only to transfer the actual contact constraints. -/
theorem Stacking.affineEnded_slab_isolation (S : Stacking) (i : ℤ) (m : ℕ) (hm : 0 < m)
    (H : AddSubgroup Z3) [H.FiniteIndex] :
    ∃ η > 0, ∀ (F : Mat4) (u : LayerIndex → Point),
      ‖F-1‖ < η → |F.det|≤1 →
      (∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → ‖u p‖<η) →
      (∀ a ∈ H, ∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → u (p+(a,0))=u p) →
      (∀ z : Z3, u (z,i)=0) → (∀ z : Z3, u (z,i+(m:ℤ))=0) →
      S.slabPackingFeasible i m F u →
      Fᵀ*F=1 ∧ ∀ p : LayerIndex, p.2∈Icc i (i+(m:ℤ)) → u p=0 := by
  let T := S.repeatSlab i m
  let L := slabPeriodLattice H m
  letI : Finite (LayerIndex ⧸ L) := AddSubgroup.index_ne_zero_iff_finite.mp (by
    change (H.prod (AddSubgroup.zmultiples (m:ℤ))).index ≠ 0
    rw [AddSubgroup.index_prod,Int.index_zmultiples,Int.natAbs_natCast]
    exact mul_ne_zero AddSubgroup.index_ne_zero_of_finite hm.ne')
  obtain ⟨η,hη,hiso⟩ := T.physicalPeriodic_isolation_mod_rigid L
  refine ⟨η,hη,?_⟩
  intro F u hF hd hsmall hH hbot htop hfeas
  let A := F-1
  let v := slabGlue H i hm u hH
  have hA : (1:Mat4)+A=F := by dsimp [A]; abel
  have hv (q : LayerIndex) : v q = u (slabWrap i m q) := rfl
  have hvs (q : LayerIndex ⧸ L) : ‖v q‖<η := by
    induction q using Quotient.inductionOn with
    | h q => exact hsmall _ (slabWrap_in_slab i hm q)
  have ht : T.physicalContactsFeasible L A v := by
    constructor
    · intro p w hw
      let a := basisCoordinates w (horizontalRoots_D3 hw)
      let q := slabWrap i m p
      have h1 : q.2∈Icc i (i+(m:ℤ)) := slabWrap_in_slab i hm p
      have h2 : (q+(a,0)).2∈Icc i (i+(m:ℤ)) := by simpa using h1
      have he := S.slabContactOK i m F u hfeas q (q+(a,0)) h1 h2 (by
        rw [S.basisCenter_horizontal_delta q w (horizontalRoots_D3 hw)]
        simp [distSq,sqr_cast,(horizontalRoots_exact w).mp hw])
      rw [S.basisCenter_horizontal_delta q w (horizontalRoots_D3 hw)] at he
      unfold physicalContactOK
      dsimp only
      rw [T.basisCenter_horizontal_delta p w (horizontalRoots_D3 hw),hA,hv,hv,slabWrap_horizontal]
      rw [show distSq 0 (asReal w,0)=2 by
        simp [distSq,sqr_cast,(horizontalRoots_exact w).mp hw]]
      exact he
    · intro p z
      let g := T.mark p.2
      let w := g.stepAt z
      have hw : w∈g.steps := g.stepAt_mem z
      let a := basisCoordinates w (g.steps_D3 hw)
      let q := slabWrap i m p
      have hg : S.mark q.2=g := rfl
      have h1 : q.2∈Icc i (i+(m:ℤ)) := slabWrap_in_slab i hm p
      have h2 : (q+(a,1)).2∈Icc i (i+(m:ℤ)) := by
        have hm' : (0:ℤ) < (m:ℤ) := by exact_mod_cast hm
        have hLo := Int.emod_nonneg p.2 hm'.ne'
        have hHi := Int.emod_lt_of_pos p.2 hm'
        change i ≤ i+p.2%(m:ℤ)+1 ∧ i+p.2%(m:ℤ)+1 ≤ i+(m:ℤ)
        omega
      have h2dist : distSq 0 (g.horizontalOffset w,g.height)=2 := by
        simp only [distSq,Prod.fst_zero,Prod.snd_zero,sub_zero]
        exact (g.adjacent_distance w (g.steps_D3 hw)).2.mpr hw
      have he := S.slabContactOK i m F u hfeas q (q+(a,1)) h1 h2 (by
        rw [S.basisCenter_upward_delta q w (g.steps_D3 hw),hg]
        exact h2dist)
      rw [S.basisCenter_upward_delta q w (g.steps_D3 hw),hg] at he
      unfold physicalContactOK
      dsimp only
      rw [T.basisCenter_upward_delta p w (g.steps_D3 hw),hA,hv,hv,slabWrap_upward_value i hm u hbot htop]
      rw [h2dist]
      exact he
  obtain ⟨horth,t,ht'⟩ := hiso A v hF hvs (by rwa [hA]) ht
  have hzero : t=0 := by
    have h := ht' ((0:LayerIndex):LayerIndex ⧸ L)
    rw [hv] at h
    change u (0,i+(0:ℤ)%(m:ℤ))=t at h
    simpa [hbot] using h.symm
  refine ⟨by rwa [hA] at horth,?_⟩
  intro p hp
  by_cases h : p.2=i+(m:ℤ)
  · simpa only [← h] using htop p.1
  · let q : LayerIndex := (p.1,p.2-i)
    have hq : slabWrap i m q=p := by
      apply Prod.ext
      · rfl
      · change i+(p.2-i)%(m:ℤ)=p.2
        rcases hp with ⟨hLo,hHi⟩
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    have he := ht' (q : LayerIndex ⧸ L)
    rwa [hv,hq,hzero] at he

#print axioms Stacking.affineEnded_slab_isolation

end
end TSStack
