import Witness.LanfordBulkChordTransfer
import Witness.LanfordFlipReferenceCells

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function LanfordGrid
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem prefix0 :
    let d := BulkPrefix050To055Cut10.datum
    ShellChords (Icc d.left d.right) 26 (Point.weightedRow (d.v 10)) (d.chordError 10:ℝ) := by
  exact BulkCell.prefix_chords (B:=BulkPrefix050To055Cut10.datum) (cut:=10) (cap:=24)
    BulkPrefix050To055Cut10.analyticEntry (by decide +kernel)
    (by decide +kernel) BulkPrefix050To055Cut10.segment

private theorem prefix1 :
    let d := BulkPrefix056To068Cut10.datum
    ShellChords (Icc d.left d.right) 26 (Point.weightedRow (d.v 10)) (d.chordError 10:ℝ) := by
  exact BulkCell.prefix_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
    BulkPrefix056To068Cut10.analyticEntry (by decide +kernel)
    (by decide +kernel) BulkPrefix056To068Cut10.segment

theorem flip_cell_chords (i : Fin 9) :
    let d := cell i
    ShellChords (Icc d.left d.right) 32 (Point.weightedRow (d.v 16)) (d.chordError 16:ℝ) := by
  fin_cases i
  · exact BulkCell.child_chords (B:=BulkPrefix050To055Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix050To055Cut10Cell053.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix0 BulkPrefix050To055Cut10Cell053.segment
  · exact BulkCell.child_chords (B:=BulkPrefix050To055Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix050To055Cut10Cell054.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix0 BulkPrefix050To055Cut10Cell054.segment
  · exact BulkCell.child_chords (B:=BulkPrefix050To055Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix050To055Cut10Cell055.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix0 BulkPrefix050To055Cut10Cell055.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell056.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell056.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell057.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell057.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell058.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell058.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell059.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell059.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell060.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell060.segment
  · exact BulkCell.child_chords (B:=BulkPrefix056To068Cut10.datum) (cut:=10) (cap:=24)
      (D:=BulkPrefix056To068Cut10Cell061.datum) (len:=6)
      rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) prefix1 BulkPrefix056To068Cut10Cell061.segment

theorem flip_cell_chord_budget (i : Fin 9) :
    let d := cell i
    0≤d.chordError 16 ∧ d.chordError 16≤(25:ℚ)/8 ∧
      10*((d.v 16).getD 0 0:ℚ)/unit+d.chordError 16≤ -(13:ℚ)/2 := by
  fin_cases i <;> decide +kernel

#print axioms flip_cell_chords
#print axioms flip_cell_chord_budget
end
end FeigenbaumTangency.LanfordFlipBox
