import NT.Combinatorics.MincNine.PendingReplay

namespace Minc

def checkSlice (ws : List WireNode) (start len : ℕ) : Bool :=
  ((ws.drop start).take len).all (fun w=>w.decode.runFast)

theorem checkSlice_extend (ws : List WireNode) (a b c : ℕ)
    (h₁ : checkSlice ws a b=true) (h₂ : checkSlice ws (a+b) c=true) :
    checkSlice ws a (b+c)=true := by
  unfold checkSlice at *
  have ht : (ws.drop a).take (b+c) =
      (ws.drop a).take b ++ (ws.drop (a+b)).take c := by
    rw [List.take_add,List.drop_drop]
  rw [ht,List.all_append,h₁,h₂,Bool.and_self]

theorem lower_bound_of_final_slice
    (h : checkSlice notReplayed 0 notReplayed.length=true)
    (A : Mat) (hA : Lines3 A) : 42≤A.permanent := by
  apply lower_bound_of_notReplayed _ A hA
  simpa [checkSlice] using h

end Minc
