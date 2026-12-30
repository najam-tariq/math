import NT.Combinatorics.MincNine.LiteralState

namespace Minc

structure WireNode where
  left : ℕ
  quota : ℕ
  keyCode : ℕ
  candidates : List ℕ
  chosen : List ℕ

def wireColumn (j : ℕ) : I := ⟨j%9, Nat.mod_lt _ (by decide)⟩

def wireRow (n : ℕ) : Row :=
  ⟨wireColumn n, wireColumn (n/9), wireColumn (n/81)⟩

def WireNode.decode (s : WireNode) : Node :=
  ⟨s.left,s.quota,fun j=>s.keyCode/256^j.val%256,
    s.candidates.map wireRow,s.chosen.map wireRow⟩

theorem Node.run_iff_wires {depth : ℕ} (ws : List WireNode)
    (h : (initial.frontier depth).map Node.encode = ws.map (fun s=>s.decode.encode)) :
    entire = ws.all (fun s=>s.decode.run) := by
  have he : initial.frontier depth=ws.map WireNode.decode := by
    apply List.map_injective_iff.mpr Node.encode_injective
    simpa [List.map_map,Function.comp_def] using h
  have hr := Node.frontier_ok depth initial
  change _=entire at hr
  rw [he,List.all_map] at hr
  exact hr.symm

end Minc
