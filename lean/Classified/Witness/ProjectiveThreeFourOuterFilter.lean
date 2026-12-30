module

public import Witness.ProjectiveThreeFourOuterFilterData

@[expose] public section

open Matrix
namespace HS.AlmostSimple.PSL34

theorem outer_table_filter (k : Fin 2) (u v : V) (hv : v ⬝ᵥ u=0)
    (h : imageChecks k (FieldRankOne.T u v)) :
    ∃ r : CandidateRow, rowBase r=k ∧ rowRaw r=FieldRankOne.T u v := by
  by_cases hU : u=0
  · subst u
    have hzero : FieldRankOne.T (0:V) v=(1:M) := by simp [FieldRankOne.T]
    rw [hzero] at h
    have hImpossible (k : Fin 2) : ¬imageChecks k (1:M) := by
      fin_cases k <;> decide +kernel
    exact (hImpossible k h).elim
  obtain ⟨j,c,hc,hn⟩ := can_normalize u hU
  let w := c⁻¹ • v
  have hDot : w ⬝ᵥ normalizedVector j=0 := by
    rw [←hn,show w=c⁻¹ • v from rfl,smul_dotProduct,dotProduct_smul,hv]
    simp
  have he : FieldRankOne.T (normalizedVector j) w=FieldRankOne.T u v := by
    rw [←hn,show w=c⁻¹ • v from rfl,FieldRankOne.T,FieldRankOne.T,
      Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]
  obtain ⟨r,hr,he'⟩ := finite_filter k j w hDot (he.symm ▸ h)
  exact ⟨r,hr,he'.trans he⟩

#print axioms outer_table_filter
end HS.AlmostSimple.PSL34
