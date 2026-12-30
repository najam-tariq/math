import Witness.LanfordSharedShellPrefix
import Witness.LanfordBulkCellReplay

namespace FeigenbaumTangency.LanfordGrid
open Set
open scoped Topology
noncomputable section

/-- The shifted midpoint minus the proposed child midpoint, with the
common denominator cleared. Checking its weighted size needs no division
or replay of the rounding algorithm. -/
def BulkCell.shiftResidual (parent child : BulkCell) (j : ℕ) : Row :=
  addRaw (scaleRaw (2*bulkGrid) (subRaw (parent.tube j).coeff (child.tube j).coeff))
    (scaleRaw ((child.lo+child.hi)-(parent.lo+parent.hi)) (parent.v j))

theorem BulkCell.shiftResidual_length (parent child : BulkCell) (j : ℕ) :
    (parent.shiftResidual child j).length =
      max (max (parent.tube j).coeff.length (child.tube j).coeff.length) (parent.v j).length := by
  simp [BulkCell.shiftResidual,addRaw,subRaw,scaleRaw]

/-- Establish an explicit residual row by independent integer checks
at each coefficient instead of normalizing several nested tabulations. -/
theorem BulkCell.shiftResidual_eq_of_coeffs (parent child : BulkCell) (j : ℕ) (expected : Row)
    (hLen : (parent.shiftResidual child j).length=expected.length)
    (hCoef : ∀ i<expected.length,
      (2*bulkGrid)*((parent.tube j).coeff.getD i 0-(child.tube j).coeff.getD i 0)+
        ((child.lo+child.hi)-(parent.lo+parent.hi))*(parent.v j).getD i 0=
      expected.getD i 0) :
    parent.shiftResidual child j=expected := by
  apply List.ext_getElem hLen
  intro i h₁ h₂
  rw [←List.getD_eq_getElem _ 0 h₁,←List.getD_eq_getElem _ 0 h₂,
    BulkCell.shiftResidual,getD_addRaw,getD_scaleRaw,getD_subRaw,getD_scaleRaw]
  exact hCoef i h₂

/-- A single kernel evaluation of the finite coefficient check. -/
theorem BulkCell.shiftResidual_eq_of_all (parent child : BulkCell) (j : ℕ) (expected : Row)
    (hLen : (parent.shiftResidual child j).length=expected.length)
    (hAll : (List.range expected.length).all (fun i => decide (
      (2*bulkGrid)*((parent.tube j).coeff.getD i 0-(child.tube j).coeff.getD i 0)+
        ((child.lo+child.hi)-(parent.lo+parent.hi))*(parent.v j).getD i 0=
      expected.getD i 0))=true) :
    parent.shiftResidual child j=expected := by
  apply shiftResidual_eq_of_coeffs parent child j expected hLen
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp hAll) i (List.mem_range.mpr hi))

private theorem weightedRow_add (x y : Row) :
    Point.weightedRow (addRaw x y)=Point.weightedRow x+Point.weightedRow y := by
  unfold Point.weightedRow
  rw [coeffs_addRaw]
  have h := lanfordWeight_sub_for_modulus (coeffs x unit+coeffs y unit) (coeffs y unit)
  rw [add_sub_cancel_right] at h
  exact eq_add_of_sub_eq h.symm

private theorem weightedRow_sub (x y : Row) :
    Point.weightedRow (subRaw x y)=Point.weightedRow x-Point.weightedRow y := by
  unfold Point.weightedRow
  rw [coeffs_subRaw,lanfordWeight_sub_for_modulus]

private theorem weightedRow_scale (k : ℤ) (x : Row) :
    Point.weightedRow (scaleRaw k x)=(k:ℝ) • Point.weightedRow x := by
  unfold Point.weightedRow
  rw [coeffs_scaleRaw,lanfordWeight_smul]

/-- A checked weighted integer residual bounds the distance from the
exact shifted affine center to the rounded child center. -/
theorem BulkCell.shiftResidual_bound (parent child : BulkCell) (j : ℕ)
    (hEntry : (Ball.exact (parent.shiftResidual child j)).weightedSize≤
      (2*bulkGrid)*(child.e j-parent.e j)) :
    ‖(parent.tube j).center+(child.mid-parent.mid) • Point.weightedRow (parent.v j)-
      (child.tube j).center‖≤child.realError j-parent.realError j := by
  have hd : (0:ℝ)<2*bulkGrid := by norm_num [bulkGrid]
  have hv : ‖Point.weightedRow (parent.shiftResidual child j)‖ ≤
      ((Ball.exact (parent.shiftResidual child j)).weightedSize:ℝ)/(unit:ℝ) :=
    Ball.weightedSize_sound (Ball.exact_sound (parent.shiftResidual child j))
  have hh : ((Ball.exact (parent.shiftResidual child j)).weightedSize:ℝ)≤
      (2*(bulkGrid:ℝ))*((child.e j:ℝ)-(parent.e j:ℝ)) := by exact_mod_cast hEntry
  have hBound := hv.trans (div_le_div_of_nonneg_right hh unitR_pos.le)
  have hK : ((child.lo:ℝ)+(child.hi:ℝ))-((parent.lo:ℝ)+(parent.hi:ℝ)) =
      (2*(bulkGrid:ℝ))*(child.mid-parent.mid) := by
    unfold BulkCell.mid
    have hgrid : (bulkGrid:ℝ)≠0 := by norm_num [bulkGrid]
    field_simp [hgrid,hd.ne']
  have he : Point.weightedRow (parent.shiftResidual child j)=
      (2*(bulkGrid:ℝ)) • ((parent.tube j).center+
        (child.mid-parent.mid) • Point.weightedRow (parent.v j)-(child.tube j).center) := by
    rw [BulkCell.shiftResidual,weightedRow_add,weightedRow_scale,weightedRow_sub,weightedRow_scale]
    push_cast
    change (2*(bulkGrid:ℝ)) • ((parent.tube j).center-(child.tube j).center)+
      (((child.lo:ℝ)+(child.hi:ℝ))-((parent.lo:ℝ)+(parent.hi:ℝ))) • Point.weightedRow (parent.v j)=_
    rw [hK,mul_smul ((2:ℝ)*bulkGrid) (child.mid-parent.mid),←smul_add]
    congr 1
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hBound
  apply le_of_mul_le_mul_left _ hd
  exact hBound.trans_eq (by dsimp only [BulkCell.realError]; ring)

/-- Check a child domain using its integer endpoints. This keeps
the comparison independent of the large coefficient arrays. -/
theorem BulkCell.rebase_domain_of_endpoints (parent child : BulkCell)
    (hl : parent.lo≤child.lo) (hr : child.hi≤parent.hi) :
    |child.mid-parent.mid|+child.width≤parent.width := by
  have hGrid : 0≤(bulkGrid:ℝ) := by norm_num [bulkGrid]
  have hlo : parent.left≤child.left :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) hGrid
  have hhi : child.right≤parent.right :=
    div_le_div_of_nonneg_right (by exact_mod_cast hr) hGrid
  rw [←BulkCell.mid_sub_width,←BulkCell.mid_sub_width] at hlo
  rw [←BulkCell.mid_add_width,←BulkCell.mid_add_width] at hhi
  have hh : |child.mid-parent.mid|≤parent.width-child.width :=
    abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
  linarith only [hh]

/-- Inherit the parent's already checked returns and charge just the
midpoint residual to the child's affine entry budget. -/
theorem BulkCell.entry_after_shared_prefix {parent child : BulkCell} {cut : ℕ}
    (hPrefix : LanfordShellSegment parent.mid parent.width 16 cut
      parent.tube parent.v parent.realError 24)
    (hSub : |child.mid-parent.mid|+child.width≤parent.width)
    (hDirection : child.v cut=parent.v cut)
    (hEntry : (Ball.exact (parent.shiftResidual child cut)).weightedSize≤
      (2*bulkGrid)*(child.e cut-parent.e cut)) :
    LanfordShellEntry child.mid child.width (16+cut) (child.tube cut).center
      (Point.weightedRow (child.v cut)) (child.realError cut) := by
  rw [hDirection]
  have h : LanfordShellEntry child.mid child.width (16+cut) (child.tube cut).center
      (Point.weightedRow (parent.v cut))
      (parent.realError cut+(child.realError cut-parent.realError cut)) :=
    LanfordShellEntry.rebase (hPrefix.entry_at (j:=cut) le_rfl)
      hSub (parent.shiftResidual_bound child cut hEntry)
  rwa [show parent.realError cut+(child.realError cut-parent.realError cut)=child.realError cut by ring] at h

#print axioms BulkCell.shiftResidual_eq_of_coeffs
#print axioms BulkCell.shiftResidual_eq_of_all
#print axioms BulkCell.rebase_domain_of_endpoints
#print axioms BulkCell.shiftResidual_bound
#print axioms BulkCell.entry_after_shared_prefix

end
end FeigenbaumTangency.LanfordGrid
