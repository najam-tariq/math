module

public import Witness.ProjectiveThreeFourOuterTable

@[expose] public section

open Matrix
namespace HS.AlmostSimple.PSL34

def scalarCheck (x : M) : Prop := x=(x 0 0) • (1:M)
instance (x : M) : Decidable (scalarCheck x) := by unfold scalarCheck; infer_instance

def imageChecks (k : Fin 2) (X : M) : Prop :=
  scalarCheck ((baseRaw k*X)^5) ∧ scalarCheck ((baseRaw k*X*baseInv k*X)^3)
instance (k : Fin 2) (X : M) : Decidable (imageChecks k X) := by unfold imageChecks; infer_instance

def normalizedVector : Fin 21 → V := ![
    ![0,0,1],
    ![0,1,0],
    ![0,1,1],
    ![0,1,ζ],
    ![0,1,(1+ζ)],
    ![1,0,0],
    ![1,0,1],
    ![1,0,ζ],
    ![1,0,(1+ζ)],
    ![1,1,0],
    ![1,1,1],
    ![1,1,ζ],
    ![1,1,(1+ζ)],
    ![1,ζ,0],
    ![1,ζ,1],
    ![1,ζ,ζ],
    ![1,ζ,(1+ζ)],
    ![1,(1+ζ),0],
    ![1,(1+ζ),1],
    ![1,(1+ζ),ζ],
    ![1,(1+ζ),(1+ζ)]]

theorem can_normalize (u : V) (h : u≠0) :
    ∃ k : Fin 21, ∃ c : K, c≠0 ∧ c • u=normalizedVector k := by
  revert h u
  decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 45000 in
theorem finite_filter (k : Fin 2) (j : Fin 21) (v : V) :
    v ⬝ᵥ normalizedVector j=0 →
    imageChecks k (FieldRankOne.T (normalizedVector j) v) →
    ∃ r : CandidateRow, rowBase r=k ∧ rowRaw r=FieldRankOne.T (normalizedVector j) v := by
  revert v j
  fin_cases k <;> decide +kernel

#print axioms finite_filter
end HS.AlmostSimple.PSL34
