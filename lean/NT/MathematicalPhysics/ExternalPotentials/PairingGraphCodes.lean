import NT.MathematicalPhysics.ExternalPotentials.TracePairingExpansion
import NT.MathematicalPhysics.ExternalPotentials.FaceContraction

namespace KontsevichExternal

open KontsevichPotential Function
open scoped NNReal BigOperators

abbrev Pairing10 := List (Fin 10 × Fin 10)

/-- The certificate's index selects one of the canonical shapes. The
remaining base-five digits number the boundary cycles of the pairing. -/
def codeKind (code : ℕ) : ℕ := code / 5^10
def graphSize (kind : ℕ) : ℕ := if kind=0 then 1 else if kind<12 then 3 else 5

theorem graphSize_pos (kind : ℕ) : 0 < graphSize kind := by
  unfold graphSize
  split <;> try omega
  split <;> omega

def codedFace (code : ℕ) (i : Fin 10) : Fin (graphSize (codeKind code)) :=
  ⟨(code % 5^10 / 5^i.val % 5) % graphSize (codeKind code),
    Nat.mod_lt _ (graphSize_pos _)⟩

def codedRepr (code : ℕ) (j : Fin (graphSize (codeKind code))) : Fin 10 :=
  ((List.finRange 10).find? fun i => codedFace code i == j).getD 0

def graphShape (kind : ℕ) : List ℕ :=
  ([[0,0,0,0,0],
    [0,0,0,1,2], [0,0,0,1,7], [0,0,1,1,2], [0,0,1,1,7], [0,0,1,2,7],
    [0,1,1,1,2], [0,1,1,1,7], [0,1,1,2,2], [0,1,1,7,7], [0,1,2,7,7], [1,1,1,2,7],
    [0,1,2,3,4], [0,1,2,3,9], [0,1,2,8,14], [1,2,3,4,7], [1,2,3,7,9], [1,2,8,14,19]]
    : List (List ℕ))[kind]?.getD []

def graphCounts : List ℕ :=
  [165,125,50,100,50,25,100,50,25,25,25,25,25,50,25,25,50,5]

def codeEdge {s : ℕ} (i j : Fin s) : ℕ := 5*min i.val j.val + max i.val j.val

def insertGraphEdge (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b::insertGraphEdge a l

theorem insertGraphEdge_perm (a : ℕ) (l : List ℕ) :
    (insertGraphEdge a l).Perm (a::l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [insertGraphEdge]
    split
    · rfl
    · exact (ih.cons b).trans (List.Perm.swap a b l)

def sortGraphEdges : List ℕ → List ℕ
  | [] => []
  | a::l => insertGraphEdge a (sortGraphEdges l)

theorem sortGraphEdges_perm (l : List ℕ) : (sortGraphEdges l).Perm l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (insertGraphEdge_perm a _).trans (ih.cons a)

def codedEdges (m : Pairing10) (code : ℕ) : List ℕ :=
  sortGraphEdges (m.map (fun p => codeEdge (codedFace code (doubleFifthCycle p.1)) (codedFace code p.1)))

/-- All checks are finite: correct endpoint constraints, surjectivity,
and actual paths to representatives, plus the indicated sorted graph. -/
def checkGraphRow (m : Pairing10) (code : ℕ) : Bool :=
  decide (codeKind code < 18) &&
    (List.finRange (graphSize (codeKind code))).all
      (fun j => codedFace code (codedRepr code j) == j) &&
    m.all (fun p => codedFace code p.2 == codedFace code (doubleFifthCycle p.1) &&
      codedFace code (doubleFifthCycle p.2) == codedFace code p.1) &&
    (List.finRange 10).all (fun i => (List.finRange 10).any
      (fun t => ((pairStep doubleFifthCycle m)^[t.val] i) == codedRepr code (codedFace code i))) &&
    codedEdges m code == graphShape (codeKind code)

theorem checkGraphRow_implies (m : Pairing10) (code : ℕ) (h : checkGraphRow m code=true) :
    codeKind code<18 ∧
    (∀ j, codedFace code (codedRepr code j)=j) ∧
    AdmissibleLabels doubleFifthCycle m (codedFace code) ∧
    (∀ i, ∃ t : Fin 10, ((pairStep doubleFifthCycle m)^[t.val] i)=codedRepr code (codedFace code i)) ∧
    codedEdges m code=graphShape (codeKind code) := by
  simpa only [checkGraphRow,AdmissibleLabels,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,List.mem_finRange,beq_iff_eq,true_implies,true_and,and_assoc] using h

def graphRowCertificate (m : Pairing10) (code : ℕ) (h : checkGraphRow m code=true) :
    FaceCertificate doubleFifthCycle m (Fin (graphSize (codeKind code))) 10 :=
  let hh := checkGraphRow_implies m code h
  ⟨codedFace code,codedRepr code,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩

noncomputable def graphEdgeValue {n s : ℕ} (hs : 0<s) (lam : Fin n → ℝ≥0) (z : Fin s → Fin n)
    (e : ℕ) : ℂ :=
  entryCovariance lam (z ⟨(e/5)%s,Nat.mod_lt _ hs⟩) (z ⟨(e%5)%s,Nat.mod_lt _ hs⟩)

private theorem entryCovariance_symm {n : ℕ} (lam : Fin n → ℝ≥0) (i j : Fin n) :
    entryCovariance lam i j=entryCovariance lam j i := by
  simp only [entryCovariance,add_comm]

theorem graphEdgeValue_codeEdge {n s : ℕ} (hs : 0<s) (hl : s≤5)
    (lam : Fin n → ℝ≥0) (z : Fin s → Fin n) (i j : Fin s) :
    graphEdgeValue hs lam z (codeEdge i j)=entryCovariance lam (z i) (z j) := by
  unfold graphEdgeValue codeEdge
  have dec (a b : Fin s) (hb : a.val ≤ b.val) :
      entryCovariance lam
        (z ⟨((5*a.val+b.val)/5)%s,Nat.mod_lt _ hs⟩)
        (z ⟨((5*a.val+b.val)%5)%s,Nat.mod_lt _ hs⟩) =
          entryCovariance lam (z a) (z b) := by
    have ha' : (5*a.val+b.val)/5=a.val := by have := b.isLt; omega
    have hb' : (5*a.val+b.val)%5=b.val := by have := b.isLt; omega
    simp only [ha',hb',Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
  rcases le_total i.val j.val with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact dec i j h
  · rw [min_eq_right h,max_eq_left h,entryCovariance_symm lam (z i) (z j)]
    exact dec j i h

theorem graphSize_le (kind : ℕ) : graphSize kind≤5 := by
  unfold graphSize
  split <;> try omega
  split <;> omega

noncomputable def graphPartition {n : ℕ} (lam : Fin n → ℝ≥0) (k : ℕ) : ℂ :=
  ∑ z : Fin (graphSize k) → Fin n,
    ((graphShape k).map (graphEdgeValue (graphSize_pos k) lam z)).prod

theorem contract_coded_row {n : ℕ} (m : Pairing10) (code : ℕ) (h : checkGraphRow m code=true)
    (lam : Fin n → ℝ≥0) :
    (∑ z : Fin 10 → Fin n, pairingProduct lam (doubleCycleEdge z) m)
      = graphPartition lam (codeKind code) := by
  rw [show doubleCycleEdge = (fun z i => (z i,z (doubleFifthCycle i))) by rfl,
    contract_pairing (graphRowCertificate m code h)]
  unfold graphPartition
  apply Finset.sum_congr rfl
  intro z _
  have he := (checkGraphRow_implies m code h).2.2.2.2
  rw [← he]
  have hp := (sortGraphEdges_perm (m.map
    (fun p => codeEdge (codedFace code (doubleFifthCycle p.1)) (codedFace code p.1))))
  unfold codedEdges
  rw [(hp.map (graphEdgeValue (graphSize_pos (codeKind code)) lam z)).prod_eq]
  unfold covarianceWord
  apply congrArg List.prod
  simp only [List.map_map,Function.comp_def,graphRowCertificate]
  apply List.map_congr_left
  intro edge _
  symm
  apply graphEdgeValue_codeEdge
  exact graphSize_le _

#print axioms contract_coded_row

end KontsevichExternal
