import NT.DiscreteGeometry.MixedPackings.PeriodQuotient
import NT.DiscreteGeometry.MixedPackings.PeriodicPolarGauge
import Mathlib.Logic.Equiv.Fin.Rotate

open Set Matrix
open scoped Matrix Matrix.Norms.Elementwise
namespace TSStack
noncomputable section
open PeriodQuotient

abbrev LayerIndex := PeriodGroup Z3

namespace Stacking

def basisCenter (S : Stacking) (q : LayerIndex) : Point :=
  S.center (q.2,siteBasisEquiv q.1)

lemma basisVector_add' (a b : Z3) : basisVector (a+b)=basisVector a+basisVector b := by
  funext i
  fin_cases i <;> simp [basisVector,Pi.add_apply] <;> ring

lemma basisVector_coordinates (z : Z3) (hz : D3 z) :
    basisVector (basisCoordinates z hz)=z :=
  congrArg Subtype.val (siteBasisEquiv.apply_symm_apply ⟨z,hz⟩)

lemma asReal_add' (a b : Z3) : asReal (a+b)=asReal a+asReal b := by
  funext i
  exact Int.cast_add (a i) (b i)

lemma basisCenter_horizontal_delta (S : Stacking) (q : LayerIndex) (w : Z3) (hw : D3 w) :
    S.basisCenter (q+(basisCoordinates w hw,0))-S.basisCenter q=(asReal w,0) := by
  change (S.horizontal (q.2+0)+asReal (basisVector (q.1+basisCoordinates w hw))-
      (S.horizontal q.2+asReal (basisVector q.1)),
    S.vertical (q.2+0)-S.vertical q.2)=(asReal w,0)
  rw [add_zero,basisVector_add',basisVector_coordinates,asReal_add',← add_assoc,
    add_sub_cancel_left,sub_self]

lemma basisCenter_upward_delta (S : Stacking) (q : LayerIndex) (w : Z3) (hw : D3 w) :
    S.basisCenter (q+(basisCoordinates w hw,1))-S.basisCenter q=
      ((S.mark q.2).horizontalOffset w,(S.mark q.2).height) := by
  change (S.horizontal (q.2+1)+asReal (basisVector (q.1+basisCoordinates w hw))-
      (S.horizontal q.2+asReal (basisVector q.1)),
    S.vertical (q.2+1)-S.vertical q.2)=
      (asReal w+(S.mark q.2).shift,(S.mark q.2).height)
  rw [S.horizontal_succ,S.vertical_succ,basisVector_add',basisVector_coordinates,
    asReal_add',add_sub_cancel_left]
  congr 1
  abel

end Stacking

lemma finRotate_transitive' (n : ℕ) (i j : Fin n) :
    ∃ k : ℕ, ((finRotate n)^[k]) i=j := by
  letI : NeZero n := NeZero.of_pos i.pos
  refine ⟨(j-i).val,?_⟩
  rw [← finCycle_eq_finRotate_iterate (k:=j-i),finCycle_apply]
  abel

lemma finRotate_eq_advance' (n : ℕ) (hn : 0<n) (i : Fin n) :
    finRotate n i = if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩ := by
  cases n with
  | zero => exact (Nat.lt_asymm hn hn).elim
  | succ n =>
    by_cases h : i.val+1<n+1
    · have hne : i≠Fin.last n := by
        intro he
        have hv : i.val=n := by simpa using congrArg Fin.val he
        omega
      rw [dif_pos h,finRotate_succ_apply]
      apply Fin.ext
      rw [Fin.val_add_one,if_neg hne]
    · have he : i=Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [dif_neg h,he,finRotate_last]
      rfl

variable {L : AddSubgroup LayerIndex}
abbrev HorizontalQuotient (L : AddSubgroup LayerIndex) := Z3 ⧸ horizontalSubgroup L

variable [Fintype (HorizontalQuotient L)]

/-- The contact model determined by the normal form of a finite
supercell. The only registry twist is at the layer wrap. -/
def realizedCell (S : Stacking) (F : NormalForm L) [Nonempty (Fin F.height)] :
    PeriodicCell (Fin F.height) (HorizontalQuotient L) where
  next := finRotate F.height
  cyclic := finRotate_transitive' F.height
  gap := fun i => S.mark (i.val:ℤ)
  proj := QuotientAddGroup.mk' (horizontalSubgroup L)
  onto := QuotientAddGroup.mk'_surjective _
  twist := fun i => if i.val+1<F.height then 0 else -(F.slip : HorizontalQuotient L)

@[simp] lemma realizedCell_gap (S : Stacking) (F : NormalForm L) [Nonempty (Fin F.height)]
    (i : Fin F.height) : (realizedCell S F).gap i=S.mark (i.val:ℤ) := rfl

theorem realizedCell_horizontal_target (S : Stacking) (F : NormalForm L) [Nonempty (Fin F.height)]
    (i : Fin F.height) (x : HorizontalQuotient L) (w : Z3) (hw : w∈horizontalRoots) :
    layerEquiv F (i,(realizedCell S F).horizontalTarget x w hw)
      =layerEquiv F (i,x)+((basisCoordinates w (horizontalRoots_D3 hw),0) : LayerIndex) := by
  exact layerEquiv_horizontal F i x (basisCoordinates w (horizontalRoots_D3 hw))

theorem realizedCell_upward_target (S : Stacking) (F : NormalForm L) [Nonempty (Fin F.height)]
    (i : Fin F.height) (x : HorizontalQuotient L)
    (z : ((realizedCell S F).gap i).Step) :
    let g := (realizedCell S F).gap i
    layerEquiv F ((realizedCell S F).next i,(realizedCell S F).upwardTarget i x z)
      =layerEquiv F (i,x)+((basisCoordinates (g.stepAt z) (g.steps_D3 (g.stepAt_mem z)),1) : LayerIndex) := by
  let g := (realizedCell S F).gap i
  let v := basisCoordinates (g.stepAt z) (g.steps_D3 (g.stepAt_mem z))
  have he : ((realizedCell S F).next i,(realizedCell S F).upwardTarget i x z)=
      advanceLayer F (i,x+(v : HorizontalQuotient L)) := by
    rw [PeriodicCell.upwardTarget]
    change (finRotate F.height i,x+((QuotientAddGroup.mk' (horizontalSubgroup L)) v+
      (if i.val+1<F.height then 0 else -(F.slip:HorizontalQuotient L))))=_
    rw [QuotientAddGroup.mk'_apply,finRotate_eq_advance' F.height F.height_pos]
    unfold advanceLayer
    split_ifs <;> simp [sub_eq_add_neg,add_assoc]
  change layerEquiv F ((realizedCell S F).next i,(realizedCell S F).upwardTarget i x z)=_
  rw [he,layerEquiv_vertical,layerEquiv_horizontal,add_assoc]
  congr 1
  change (QuotientAddGroup.mk' L) (v,0)+(QuotientAddGroup.mk' L) (0,1)=_
  rw [← map_add]
  change (QuotientAddGroup.mk' L) (v+0,0+1) = (QuotientAddGroup.mk' L) (v,1)
  simp

#print axioms Stacking.basisCenter_upward_delta
#print axioms realizedCell_upward_target

end
end TSStack
