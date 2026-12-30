import NT.Combinatorics.MincNine.Sound
import NT.Combinatorics.MincNine.Permanent

namespace Minc
open Finset
open scoped BigOperators
set_option maxRecDepth 2048

def extremizer : I→Row := fun i=>extremizerRows[i.val]'(by simpa [extremizerRows] using i.isLt)

theorem extremizer_list : List.ofFn extremizer=extremizerRows := by
  apply List.ext_getElem
  · rfl
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

theorem upper_witness :
    ∃ A : Mat, Lines3 A ∧ Binary A ∧ A.permanent=42 := by
  refine ⟨mat extremizer, ?_, ?_,?_⟩
  · unfold Lines3
    decide +kernel
  · unfold Binary
    decide +kernel
  · rw [show (mat extremizer).permanent=count (List.ofFn extremizer) 0 from
        (count_matrix extremizer).symm,extremizer_list]
    decide +kernel

/-- A successful exhaustive certificate implies the lower bound over
the entire integer class, without assuming a binary minimizer. -/
theorem lower_bound_of_search (hSearch : entire=true) (A : Mat) (hA : Lines3 A) :
    42≤A.permanent := by
  classical
  obtain ⟨p,q,hCanonical⟩ := canonical_repr A
  let B := permute A p q
  have hB : Lines3 B := permute_lines hA p q
  let hR (i : I) := row_from_sum (B i) (hB.1 i)
  let R : I→Row := fun i=>(hR i).choose
  have hRe (i : I) : (R i).val=B i := (hR i).choose_spec.2
  have hRr (i : I) : R i∈rows := (hR i).choose_spec.1
  have he : mat R=B := funext hRe
  have hl : Lines3 (mat R) := he.symm ▸ hB
  have hc : Canonical (mat R) := he.symm ▸ hCanonical
  have hbalance : balance (List.ofFn R)=(fun _=>3) :=
    funext (balance_all R hl)
  have hvalid : search (List.ofFn R).length (pack (balance (List.ofFn R))) initKeys rows []=true := by
    rw [hbalance,pack_const_three,List.length_ofFn]
    exact hSearch
  have hmem (s : Row) (hs : s∈List.ofFn R) : s∈rows := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hs
    exact hi ▸ hRr i
  have hcount := follows_search hl hc (List.ofFn R) [] initKeys rows rfl init_records hmem hvalid
  rwa [count_matrix,show (Matrix.of fun i j=>(R i).val j : Mat)=mat R from rfl,
    he,permute_permanent] at hcount

#print axioms upper_witness
#print axioms lower_bound_of_search

end Minc
