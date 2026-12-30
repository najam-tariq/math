import NT.Combinatorics.MincNine.FirstBatch

namespace Minc

/-- A window of consecutive children of one frontier node. -/
def childSlice (w : WireNode) (start len : ℕ) : Bool :=
  ((w.decode.children.drop start).take len).all Node.runFast

theorem childSlice_extend (w : WireNode) (a b c : ℕ)
    (hb : childSlice w a b = true) (hc : childSlice w (a+b) c = true) :
    childSlice w a (b+c) = true := by
  unfold childSlice at *
  have h : (w.decode.children.drop a).take (b+c) =
      (w.decode.children.drop a).take b ++ (w.decode.children.drop (a+b)).take c := by
    rw [List.take_add,List.drop_drop]
  rw [h,List.all_append,hb,hc,Bool.and_self]

theorem runFast_of_childSlice (w : WireNode)
    (h : childSlice w 0 w.decode.children.length = true) : w.decode.runFast = true := by
  have h₁ : w.decode.children.all Node.runFast = true := by simpa [childSlice] using h
  have h₂ : w.decode.children.all Node.run = true :=
    (congrArg w.decode.children.all (funext Node.runFast_eq)).symm.trans h₁
  exact (Node.runFast_eq _).trans ((Node.one_step _).symm.trans h₂)

theorem checkSlice_single (ws : List WireNode) (i : ℕ) (hi : i < ws.length)
    (h : ws[i].decode.runFast = true) : checkSlice ws i 1 = true := by
  unfold checkSlice
  rw [List.drop_eq_getElem_cons hi]
  change (ws[i].decode.runFast && true) = true
  rw [h]
  rfl

theorem remaining_single_of_children (i : ℕ) (hi : i < remainingWires.length)
    (h : childSlice remainingWires[i] 0 remainingWires[i].decode.children.length = true) :
    checkSlice remainingWires i 1 = true :=
  checkSlice_single remainingWires i hi (runFast_of_childSlice _ h)

end Minc
