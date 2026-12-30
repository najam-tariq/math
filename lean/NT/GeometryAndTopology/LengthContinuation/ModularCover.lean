import NT.GeometryAndTopology.LengthContinuation.RealBase
import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

namespace FGLength

open Matrix ModularGroup Set
open scoped MatrixGroups UpperHalfPlane

abbrev SLZ := SL(2,ℤ)

def integralA : SLZ := ⟨!![2,1;1,1],by norm_num [Matrix.det_fin_two_of]⟩
def integralB : SLZ := ⟨!![2,-1;-1,1],by norm_num [Matrix.det_fin_two_of]⟩
def negIntegral : SLZ := ⟨((-1): Matrix (Fin 2) (Fin 2) ℤ),by simp [det_neg]⟩

def integralGroup : Subgroup SLZ := Subgroup.closure {integralA,integralB,negIntegral}

theorem integralA_mem : integralA ∈ integralGroup :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem integralB_mem : integralB ∈ integralGroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem negIntegral_mem : negIntegral ∈ integralGroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

local macro "modularWord" : tactic =>
  `(tactic| (apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))

theorem T6_eq :
    T^6=negIntegral*(integralA*integralB*integralA⁻¹*integralB⁻¹) := by modularWord

theorem T6_mem : T^6 ∈ integralGroup := by
  rw [T6_eq]
  exact integralGroup.mul_mem negIntegral_mem
    (integralGroup.mul_mem
      (integralGroup.mul_mem (integralGroup.mul_mem integralA_mem integralB_mem)
        (integralGroup.inv_mem integralA_mem)) (integralGroup.inv_mem integralB_mem))

private theorem S_inv_word : S⁻¹=S^3 := by modularWord
private theorem T_inv_word : T⁻¹=(S*T)^5*S := by modularWord

def Sshift (k : Fin 6) : Fin 6 := ⟨(k.val+3)%6, Nat.mod_lt _ (by decide)⟩

theorem stepS_mem (k : Fin 6) :
    T^k.val*S*(T^(Sshift k).val)⁻¹ ∈ integralGroup := by
  have A := integralA_mem
  have B := integralB_mem
  have a := integralGroup.inv_mem A
  have b := integralGroup.inv_mem B
  have n := negIntegral_mem
  fin_cases k
  · change T^(0:ℕ)*S*(T^(3:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(0:ℕ)*S*(T^(3:ℕ))⁻¹=negIntegral*(integralB⁻¹*integralA⁻¹) by modularWord]
    exact integralGroup.mul_mem n (integralGroup.mul_mem b a)
  · change T^(1:ℕ)*S*(T^(4:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(1:ℕ)*S*(T^(4:ℕ))⁻¹=negIntegral*(integralA*integralB⁻¹*integralA⁻¹) by modularWord]
    exact integralGroup.mul_mem n (integralGroup.mul_mem (integralGroup.mul_mem A b) a)
  · change T^(2:ℕ)*S*(T^(5:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(2:ℕ)*S*(T^(5:ℕ))⁻¹=
      negIntegral*(integralA*integralB*integralA*integralB⁻¹*integralA⁻¹) by modularWord]
    exact integralGroup.mul_mem n
      (integralGroup.mul_mem (integralGroup.mul_mem
        (integralGroup.mul_mem (integralGroup.mul_mem A B) A) b) a)
  · change T^(3:ℕ)*S*(T^(0:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(3:ℕ)*S*(T^(0:ℕ))⁻¹=integralA*integralB by modularWord]
    exact integralGroup.mul_mem A B
  · change T^(4:ℕ)*S*(T^(1:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(4:ℕ)*S*(T^(1:ℕ))⁻¹=integralA*integralB*integralA⁻¹ by modularWord]
    exact integralGroup.mul_mem (integralGroup.mul_mem A B) a
  · change T^(5:ℕ)*S*(T^(2:ℕ))⁻¹ ∈ integralGroup
    rw [show T^(5:ℕ)*S*(T^(2:ℕ))⁻¹=integralA*integralB*integralA⁻¹*integralB⁻¹*integralA⁻¹ by modularWord]
    exact integralGroup.mul_mem (integralGroup.mul_mem
      (integralGroup.mul_mem (integralGroup.mul_mem A B) a) b) a

def sixCosets : Set SLZ :=
  {x | ∃ k : Fin 6, ∃ g ∈ integralGroup, x=g*T^k.val}

theorem one_in_sixCosets : 1∈sixCosets :=
  ⟨0,1,integralGroup.one_mem,by norm_num⟩

theorem right_T {x : SLZ} (hx : x∈sixCosets) : x*T∈sixCosets := by
  obtain ⟨i,g,hg,rfl⟩ := hx
  rw [mul_assoc,←pow_succ]
  by_cases hi : i.val+1<6
  · exact ⟨⟨i.val+1,hi⟩,g,hg,rfl⟩
  · have he : i.val+1=6 := by omega
    rw [he]
    exact ⟨0,g*T^6,integralGroup.mul_mem hg T6_mem,by norm_num⟩

theorem right_S {x : SLZ} (hx : x∈sixCosets) : x*S∈sixCosets := by
  obtain ⟨i,g,hg,rfl⟩ := hx
  refine ⟨Sshift i,g*(T^i.val*S*(T^(Sshift i).val)⁻¹),
    integralGroup.mul_mem hg (stepS_mem i),?_⟩
  simp [mul_assoc]

def rightStable : Submonoid SLZ where
  carrier := {x | ∀ g∈sixCosets, g*x∈sixCosets}
  one_mem' := by intro g hg; simpa using hg
  mul_mem' := by
    intro a b ha hb g hg
    rw [←mul_assoc]
    exact hb _ (ha _ hg)

def rightStableGroup : Subgroup SLZ where
  carrier := {x | x∈rightStable ∧ x⁻¹∈rightStable}
  one_mem' := ⟨rightStable.one_mem,by simpa using rightStable.one_mem⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨rightStable.mul_mem ha.1 hb.1, by
      rw [_root_.mul_inv_rev]
      exact rightStable.mul_mem hb.2 ha.2⟩
  inv_mem' := by intro a ha; exact ⟨ha.2,by simpa using ha.1⟩

theorem S_in_stabilizer : S∈rightStableGroup :=
  ⟨fun _ hg => right_S hg, by
    rw [S_inv_word]
    exact rightStable.pow_mem (fun _ hg => right_S hg) _⟩

theorem T_in_stabilizer : T∈rightStableGroup :=
  ⟨fun _ hg => right_T hg, by
    rw [T_inv_word]
    exact rightStable.mul_mem
      (rightStable.pow_mem (rightStable.mul_mem (fun _ hg=>right_S hg) (fun _ hg=>right_T hg)) _)
      (fun _ hg=>right_S hg)⟩

/-- Every integral matrix lies in one of the six displayed right cosets. -/
theorem six_coset_cover (x : SLZ) : x∈sixCosets := by
  have hs : Subgroup.closure ({S,T} : Set SLZ) ≤ rightStableGroup := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl
    · exact S_in_stabilizer
    · exact T_in_stabilizer
  have hx : x∈rightStableGroup := hs (by rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top _)
  have h := hx.1 1 one_in_sixCosets
  simpa only [one_mul] using h

/-- The marked subgroup and its central sign cover the upper-half plane
with six translates of the already verified modular domain. -/
theorem six_domain_cover (z : ℍ) :
    ∃ (i : Fin 6) (g : SLZ), g∈integralGroup ∧
      ∃ y ∈ ModularGroup.fd, z=g • (T^i.val • y) := by
  obtain ⟨q,hq⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨i,g,hg,he⟩ := six_coset_cover (q⁻¹)
  refine ⟨i,g,hg,q • z,hq,?_⟩
  rw [←SemigroupAction.mul_smul,←he,inv_smul_smul]

#print axioms six_coset_cover
#print axioms six_domain_cover

end FGLength
