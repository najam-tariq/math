import NT.Combinatorics.MincNine.LargestFacts

namespace Minc
set_option maxRecDepth 4096

private theorem all_split_three {α : Type*} (p : α→Bool) (xs : List α)
    (h₁ : (xs.take 4).all p=true) (h₂ : ((xs.drop 4).take 8).all p=true)
    (h₃ : (xs.drop 12).all p=true) : xs.all p=true := by
  have hf : (xs.take 12).all p=true := by
    have h := (List.take_add (l:=xs) (i:=4) (j:=8))
    change xs.take 12=xs.take 4++(xs.drop 4).take 8 at h
    rw [h,List.all_append,h₁,h₂]
    rfl
  calc
    xs.all p = (xs.take 12++xs.drop 12).all p :=
      congrArg (·.all p) (List.take_append_drop 12 xs).symm
    _ = true := by rw [List.all_append,hf,h₃]; rfl

private theorem any_of_some {α : Type*} {f : α→Bool} {r : Option α} {x : α}
    (h : r=some x) (hx : f x=true) : r.any f=true := by
  rw [h]
  exact hx

theorem residual127_check :
    pendingWires[127]?.any (fun s=>s.decode.runFast)=true := by
  have hlookup : pendingWires[127]?=some largeWire := List.getElem?_eq_getElem _
  have hchecked : largeChildren.all Node.runFast=true :=
    all_split_three _ _ largeFirst largeMiddle largeLast
  have hchecked' : largeChildren.all Node.run=true := by
    exact (congrArg largeChildren.all (funext Node.runFast_eq)).symm.trans hchecked
  have hrun : largeWire.decode.runFast=true := calc
    _ = largeWire.decode.run := Node.runFast_eq _
    _ = largeChildren.all Node.run := (Node.one_step _).symm
    _ = true := hchecked'
  rw [hlookup,Option.any_some]
  exact hrun

#print axioms residual127_check

end Minc
