import Witness.LanfordBulkChordEntry

namespace FeigenbaumTangency.LanfordGrid
open Set Function
noncomputable section

def BulkCell.chordError (B : BulkCell) (j : ℕ) : ℚ :=
  ((B.e j:ℚ)/(unit:ℚ))/(((B.hi-B.lo:ℤ):ℚ)/(2*bulkGrid))

theorem BulkCell.chordError_cast (B : BulkCell) (j : ℕ) :
    (B.chordError j:ℝ)=B.realError j/B.width := by
  unfold BulkCell.chordError BulkCell.realError BulkCell.width
  push_cast
  rfl

theorem BulkCell.width_positive (B : BulkCell) (h : B.lo<B.hi) : 0<B.width :=
  div_pos (by exact_mod_cast sub_pos.mpr h) (by norm_num [bulkGrid])

theorem BulkCell.prefix_chords {B : BulkCell} {cut cap : ℕ}
    (hE : BulkEntryCheck B) (hlo : B.lo<B.hi)
    (hErr : (4:ℚ)/10^16≤B.chordError 0)
    (h : LanfordShellSegment B.mid B.width 16 cut B.tube B.v B.realError cap) :
    ShellChords (Icc B.left B.right) (16+cut) (Point.weightedRow (B.v cut))
      (B.chordError cut:ℝ) := by
  have hsub : Icc B.left B.right⊆Icc (0:ℝ) (5/12) :=
    Icc_subset_Icc (by rw [←B.mid_sub_width]; exact hE.low.le)
      (hE.high.trans (by norm_num [lanfordDepth32High]))
  have herr : (4:ℝ)/10^16≤(B.chordError 0:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hErr
  have h0 := bulk_prefix_chords.mono hsub herr
  rw [hE.direction_row,B.chordError_cast,←B.mid_sub_width,←B.mid_add_width] at h0
  rw [B.chordError_cast,←B.mid_sub_width,←B.mid_add_width]
  exact h.chords (B.width_positive hlo) h0 cut le_rfl

/-- Restrict the parent chord to the child interval. Translation of the
affine center does not alter the direction or introduce a new error. -/
theorem BulkCell.child_chords {B D : BulkCell} {cut len cap : ℕ}
    (hc : cut+len=16) (hlo : B.lo≤D.lo) (hhi : D.hi≤B.hi) (hD : D.lo<D.hi)
    (hdir : D.v cut=B.v cut) (herr : B.chordError cut≤D.chordError cut)
    (hpre : ShellChords (Icc B.left B.right) (16+cut) (Point.weightedRow (B.v cut))
      (B.chordError cut:ℝ))
    (h : LanfordShellSegment D.mid D.width (16+cut) len
      (fun j => D.tube (cut+j)) (fun j => D.v (cut+j)) (fun j => D.realError (cut+j)) cap) :
    ShellChords (Icc D.left D.right) 32 (Point.weightedRow (D.v 16)) (D.chordError 16:ℝ) := by
  have hg : 0≤(bulkGrid:ℝ) := by norm_num [bulkGrid]
  have hsub : Icc D.left D.right⊆Icc B.left B.right :=
    Icc_subset_Icc (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hg)
      (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hg)
  have h0 := hpre.mono hsub ((Rat.cast_le (K:=ℝ)).mpr herr)
  rw [←hdir,D.chordError_cast,←D.mid_sub_width,←D.mid_add_width] at h0
  have he := h.chords (D.width_positive hD) h0 len le_rfl
  simp only [D.mid_sub_width,D.mid_add_width,hc,Nat.add_assoc] at he
  rw [D.chordError_cast]
  exact he

#print axioms BulkCell.prefix_chords
#print axioms BulkCell.child_chords
end
end FeigenbaumTangency.LanfordGrid
