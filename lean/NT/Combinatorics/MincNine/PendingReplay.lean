import NT.Combinatorics.MincNine.LargestReplay

namespace Minc
set_option maxHeartbeats 0
set_option maxRecDepth 15000

/-- The residual state which has no certificate among the tested
single-subset capacity inequalities. -/
theorem residual147_check :
    pendingWires[147]?.any (fun s=>s.decode.runFast)=true := by decide +kernel

/-- This surviving prefix contains the binary permanent-42 witness. -/
theorem residual307_check :
    pendingWires[307]?.any (fun s=>s.decode.runFast)=true := by decide +kernel

def notReplayed : List WireNode :=
  ((pendingWires.zipIdx).filter (fun p=> p.2!=127 && p.2!=147 && p.2!=307)).map Prod.fst

theorem notReplayed_count : notReplayed.length=309 := by decide +kernel

theorem lower_bound_of_notReplayed (h : notReplayed.all (fun s=>s.decode.runFast)=true)
    (A : Mat) (hA : Lines3 A) : 42≤A.permanent := by
  apply lower_bound_of_pending _ A hA
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hw
  have hlookup : pendingWires[i]?=some w := by
    rw [List.getElem?_eq_getElem hi,he]
  by_cases h₀ : i=127
  · have hh := residual127_check
    rw [←h₀,hlookup] at hh
    exact hh
  by_cases h₁ : i=147
  · have hh := residual147_check
    rw [←h₁,hlookup] at hh
    exact hh
  by_cases h₂ : i=307
  · have hh := residual307_check
    rw [←h₂,hlookup] at hh
    exact hh
  apply List.all_eq_true.mp h
  apply List.mem_map.mpr
  refine ⟨(w,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr hlookup,?_⟩,rfl⟩
  simp [h₀,h₁,h₂]

#print axioms residual147_check
#print axioms residual307_check
#print axioms lower_bound_of_notReplayed

end Minc
