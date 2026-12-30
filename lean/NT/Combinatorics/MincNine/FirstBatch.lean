import NT.Combinatorics.MincNine.ReplaySlices

namespace Minc
set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem replay0ToFour : checkSlice notReplayed 0 4=true := by decide +kernel

theorem replayFourToSeven : checkSlice notReplayed 4 3=true := by decide +kernel

theorem replayFirstSeven : checkSlice notReplayed 0 7=true :=
  checkSlice_extend notReplayed 0 4 3 replay0ToFour replayFourToSeven

def remainingWires : List WireNode := notReplayed.drop 7

theorem remaining_count : remainingWires.length=302 := by decide +kernel

theorem lower_bound_of_remaining (h : remainingWires.all (fun s=>s.decode.runFast)=true)
    (A : Mat) (hA : Lines3 A) : 42≤A.permanent := by
  apply lower_bound_of_notReplayed _ A hA
  rw [←List.take_append_drop 7 notReplayed,List.all_append]
  have h7 : (notReplayed.take 7).all (fun s=>s.decode.runFast)=true := by
    simpa only [checkSlice,List.drop_zero] using replayFirstSeven
  have hrest : (notReplayed.drop 7).all (fun s=>s.decode.runFast)=true := h
  rw [h7,hrest]
  rfl

theorem lower_bound_of_remaining_slice
    (h : checkSlice remainingWires 0 remainingWires.length=true)
    (A : Mat) (hA : Lines3 A) : 42≤A.permanent := by
  apply lower_bound_of_remaining _ A hA
  simpa [checkSlice] using h

#print axioms replayFirstSeven
#print axioms lower_bound_of_remaining

end Minc
