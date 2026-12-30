import NT.Combinatorics.MincNine.WireFour
import NT.Combinatorics.MincNine.WireCuts
import NT.Combinatorics.MincNine.FastSearch
import NT.Combinatorics.MincNine.Statement

namespace Minc
set_option maxHeartbeats 0
set_option maxRecDepth 15000

theorem fourComplete : (initial.frontier 4).map Node.encode =
    wireFour.map (fun s=>s.decode.encode) := by decide +kernel

def decodeCut (n : ℕ) : Option Cut :=
  if n=0 then none else
    let x := n-1
    some ⟨x%512,x/512%4,x/2048%2==1⟩

def cutValid (p : WireNode×ℕ) : Bool :=
  match decodeCut p.2 with
  | none => true
  | some c => p.1.decode.cutCheck c

def pending : List (WireNode×ℕ)→List WireNode :=
  List.filterMap fun p=>if (decodeCut p.2).isSome then none else some p.1

theorem pending_exact (ws : List WireNode) (codes : List ℕ)
    (hl : ws.length=codes.length) (hc : (ws.zip codes).all cutValid=true) :
    ws.all (fun s=>s.decode.run)=(pending (ws.zip codes)).all (fun s=>s.decode.run) := by
  induction ws generalizing codes with
  | nil => simp [pending]
  | cons w ws ih =>
    cases codes with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hc
      have he := ih cs hl hc.2
      cases h : decodeCut c with
      | none =>
        have hpend : pending ((w,c)::ws.zip cs)=w::pending (ws.zip cs) := by
          simp [pending,h]
        simp only [List.zip_cons_cons,hpend,List.all_cons,he]
      | some cut =>
        have hrun : w.decode.run=true := Node.run_of_cut _ cut (by simpa [cutValid,h] using hc.1)
        have hpend : pending ((w,c)::ws.zip cs)=pending (ws.zip cs) := by
          simp [pending,h]
        simp only [List.zip_cons_cons,hpend,hrun,List.all_cons,Bool.true_and,he]

theorem codes_width : wireFour.length=cutCodes.length := by decide +kernel

theorem validWireCuts : (wireFour.zip cutCodes).all cutValid=true := by decide +kernel

def pendingWires : List WireNode := pending (wireFour.zip cutCodes)

theorem wire_count : wireFour.length=914 ∧ pendingWires.length=312 := by decide +kernel

theorem lower_bound_of_pending (h : pendingWires.all (fun s=>s.decode.runFast)=true)
    (A : Mat) (hA : Lines3 A) : 42≤A.permanent := by
  apply lower_bound_of_search _ _ hA
  rw [Node.run_iff_wires wireFour fourComplete,pending_exact wireFour cutCodes codes_width validWireCuts]
  simpa only [Node.runFast_eq,pendingWires] using h

#print axioms fourComplete
#print axioms validWireCuts
#print axioms lower_bound_of_pending

end Minc
