import NT.GeometryAndTopology.LengthContinuation.ModularCover
import Mathlib.NumberTheory.ModularForms.Cusps

namespace FGLength

open Matrix Matrix.SpecialLinearGroup ModularGroup GeneralLinearGroup OnePoint
open scoped MatrixGroups

noncomputable section

def projectiveIntegral : Subgroup (GL (Fin 2) ℝ) :=
  integralGroup.map (mapGL ℝ)

private theorem T_fixes_infty :
    mapGL ℝ (T:SLZ) • (OnePoint.infty:OnePoint ℝ) = OnePoint.infty := by
  simp [OnePoint.smul_infty_eq_self_iff,ModularGroup.T]

private theorem T_pow_fixes_infty (n : ℕ) :
    mapGL ℝ (T^n:SLZ) • (OnePoint.infty:OnePoint ℝ) = OnePoint.infty := by
  rw [map_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,SemigroupAction.mul_smul,T_fixes_infty,ih]

private theorem infinity_is_integral_cusp : IsCusp (OnePoint.infty:OnePoint ℝ) projectiveIntegral := by
  refine ⟨mapGL ℝ (T^6:SLZ),⟨T^6,T6_mem,rfl⟩,?_,T_pow_fixes_infty 6⟩
  have he : ((mapGL ℝ (T^6:SLZ) : GL (Fin 2) ℝ): Matrix (Fin 2) (Fin 2) ℝ)=!![1,6;0,1] := by
    change (Int.castRingHom ℝ).mapMatrix ((T^6:SLZ).val) = !![1,6;0,1]
    rw [←zpow_natCast,ModularGroup.coe_T_zpow]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨fun ⟨a,ha⟩=>zero_ne_one' ℝ ?_,?_⟩
  · have h := congr_fun₂ ha 0 1
    rw [he] at h
    norm_num at h
  · rw [Matrix.discr_fin_two, he,Matrix.trace_fin_two_of,Matrix.det_fin_two_of]
    norm_num

/-- The cusp set of the integral starting group is one orbit, that of
infinity. This uses the exact six-coset cover, not an orbifold classification. -/
theorem unique_integral_cusp_orbit (x : OnePoint ℝ) :
    IsCusp x projectiveIntegral ↔
      ∃ g∈integralGroup, x=mapGL ℝ g • OnePoint.infty := by
  constructor
  · intro hx
    have hle : projectiveIntegral ≤ 𝒮ℒ := by
      rintro _ ⟨g,_,rfl⟩
      exact ⟨g,rfl⟩
    obtain ⟨q,rfl⟩ := isCusp_SL2Z_iff'.mp (hx.mono hle)
    obtain ⟨i,g,hg,he⟩ := six_coset_cover q
    refine ⟨g,hg,?_⟩
    rw [he,map_mul,SemigroupAction.mul_smul,T_pow_fixes_infty]
  · rintro ⟨g,hg,rfl⟩
    exact infinity_is_integral_cusp.smul_of_mem ⟨g,hg,rfl⟩

#print axioms unique_integral_cusp_orbit

end
end FGLength
