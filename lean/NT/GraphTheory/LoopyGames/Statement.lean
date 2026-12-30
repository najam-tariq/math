import NT.GraphTheory.LoopyGames.Input
import NT.GraphTheory.LoopyGames.Connectivity

namespace KNSV

/-- The first equivalence in Conjecture 8.1 of arXiv:2609.07728v2,
using the source's forest expansions. The loopy key stores the exponent
of the deletion variable and the sorted multiset of x-indices. -/
def loopyCoeff (n : Nat) (es : List Edge) (t : Nat) (x : List Nat) : Nat :=
  if t=es.length-x.sum then normalizedLoopyCoeff n es x else 0

def Conjecture8_1_first : Prop :=
  ∀ (n m : Nat) (g h : List Edge), SimpleEncoding n g → SimpleEncoding m h →
    (loopyCoeff n g=loopyCoeff m h ↔ uCoeff n g=uCoeff m h)

/-- Equal U-polynomials and the strict coefficient disagreement at the
archived output monomial. Either graph has 24 edges, so t has exponent 16. -/
def ArchivedWitness : Prop :=
  uCoeff 13 graphG=uCoeff 13 graphH ∧
  loopyCoeff 13 graphG 16 [0,0,0,0,3,5]=6471 ∧
  loopyCoeff 13 graphH 16 [0,0,0,0,3,5]=6472

theorem refutes_8_1_of_archived (h : ArchivedWitness) : ¬Conjecture8_1_first := by
  intro hc
  have he := (hc 13 13 graphG graphH graphG_simple graphH_simple).mpr h.1
  have hv := congrFun (congrFun he 16) [0,0,0,0,3,5]
  rw [h.2.1,h.2.2] at hv
  omega

private theorem connection_edge (es : List Edge) (i j : Nat) (h : (i,j)∈es) :
    Connected es i j := Relation.EqvGen.rel _ _ h

theorem graphG_connected (v : Fin 13) : Connected graphG 9 v.val := by
  fin_cases v
  · change Connected graphG 9 0
    exact (Relation.EqvGen.trans _ _ _ (connection_edge graphG 9 10 (by decide)) (Relation.EqvGen.symm _ _ (connection_edge graphG 0 10 (by decide))))
  · change Connected graphG 9 1
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 1 9 (by decide)))
  · change Connected graphG 9 2
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 2 9 (by decide)))
  · change Connected graphG 9 3
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 3 9 (by decide)))
  · change Connected graphG 9 4
    exact (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (connection_edge graphG 8 9 (by decide))) (Relation.EqvGen.symm _ _ (connection_edge graphG 4 8 (by decide))))
  · change Connected graphG 9 5
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 5 9 (by decide)))
  · change Connected graphG 9 6
    exact (Relation.EqvGen.trans _ _ _ (connection_edge graphG 9 10 (by decide)) (Relation.EqvGen.symm _ _ (connection_edge graphG 6 10 (by decide))))
  · change Connected graphG 9 7
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 7 9 (by decide)))
  · change Connected graphG 9 8
    exact (Relation.EqvGen.symm _ _ (connection_edge graphG 8 9 (by decide)))
  · change Connected graphG 9 9
    exact Relation.EqvGen.refl _
  · change Connected graphG 9 10
    exact (connection_edge graphG 9 10 (by decide))
  · change Connected graphG 9 11
    exact (connection_edge graphG 9 11 (by decide))
  · change Connected graphG 9 12
    exact (connection_edge graphG 9 12 (by decide))

theorem graphH_connected (v : Fin 13) : Connected graphH 9 v.val := by
  fin_cases v
  · change Connected graphH 9 0
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 0 9 (by decide)))
  · change Connected graphH 9 1
    exact (Relation.EqvGen.trans _ _ _ (connection_edge graphH 9 10 (by decide)) (Relation.EqvGen.symm _ _ (connection_edge graphH 1 10 (by decide))))
  · change Connected graphH 9 2
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 2 9 (by decide)))
  · change Connected graphH 9 3
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 3 9 (by decide)))
  · change Connected graphH 9 4
    exact (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (connection_edge graphH 0 9 (by decide))) (connection_edge graphH 0 4 (by decide)))
  · change Connected graphH 9 5
    exact (Relation.EqvGen.trans _ _ _ (connection_edge graphH 9 10 (by decide)) (Relation.EqvGen.symm _ _ (connection_edge graphH 5 10 (by decide))))
  · change Connected graphH 9 6
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 6 9 (by decide)))
  · change Connected graphH 9 7
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 7 9 (by decide)))
  · change Connected graphH 9 8
    exact (Relation.EqvGen.symm _ _ (connection_edge graphH 8 9 (by decide)))
  · change Connected graphH 9 9
    exact Relation.EqvGen.refl _
  · change Connected graphH 9 10
    exact (connection_edge graphH 9 10 (by decide))
  · change Connected graphH 9 11
    exact (connection_edge graphH 9 11 (by decide))
  · change Connected graphH 9 12
    exact (connection_edge graphH 9 12 (by decide))

#print axioms refutes_8_1_of_archived
#print axioms graphG_connected
#print axioms graphH_connected

end KNSV
