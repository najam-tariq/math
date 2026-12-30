import Mathlib

namespace KruskalLength

open LinearMap Submodule
open scoped BigOperators

section Coordinate

variable {α V : Type*} [Fintype α] [AddCommGroup V] [Module ℝ V]

/-- Finite linear combination of a family, in coordinate-vector form. -/
noncomputable def fromCoords (v : α → V) : (α → ℝ) →ₗ[ℝ] V :=
  ∑ i, (LinearMap.proj i).smulRight (v i)

@[simp] theorem fromCoords_apply (v : α → V) (x : α → ℝ) :
    fromCoords v x=∑ i, x i • v i := by simp [fromCoords,LinearMap.sum_apply]

theorem fromCoords_single [DecidableEq α] (v : α → V) (i : α) :
    fromCoords v (Pi.single i 1)=v i := by simp [Pi.single_apply,ite_smul]

theorem fromCoords_injective_iff (v : α → V) :
    Function.Injective (fromCoords v) ↔ LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hi w hw i
    have he : fromCoords v w=fromCoords v (0 : α → ℝ) := by simpa using hw
    exact congrFun (hi he) i
  · intro hi x y h
    have he : fromCoords v (x-y)=0 := by rw [map_sub,h,sub_self]
    funext i
    exact sub_eq_zero.mp (hi (x-y) (by simpa only [fromCoords_apply] using he) i)

theorem exists_coord_embedding (n : ℕ) (h : n ≤ Module.finrank ℝ V) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] V, Function.Injective f := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨fromCoords v,(fromCoords_injective_iff v).mpr hv⟩

end Coordinate

section Restriction

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]

/-- Any M-dimensional input restriction contains a further restriction
whose image in the quotient has dimension M minus the kernel dimension
(truncated at zero). -/
theorem lower_effective_restriction (Q : U →ₗ[ℝ] V) {M : ℕ}
    (T : (Fin M → ℝ) →ₗ[ℝ] U) (hT : Function.Injective T) :
    ∃ R : (Fin (M-Module.finrank ℝ Q.ker) → ℝ) →ₗ[ℝ] V,
      Function.Injective R ∧
      ∃ S : (Fin (M-Module.finrank ℝ Q.ker) → ℝ) →ₗ[ℝ] (Fin M → ℝ),
        R=(Q.comp T).comp S := by
  let F := Q.comp T
  let s := Module.finrank ℝ Q.ker
  let E : F.ker →ₗ[ℝ] Q.ker := (T.comp F.ker.subtype).codRestrict Q.ker fun u => u.property
  have hE : Function.Injective E := by
    intro x y h
    apply Subtype.ext
    exact hT (congrArg Subtype.val h)
  have hK : Module.finrank ℝ F.ker ≤ s := LinearMap.finrank_le_finrank_of_injective hE
  have hdim := F.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  obtain ⟨J,hJ⟩ := exists_coord_embedding (M-s)
    (show M-s ≤ Module.finrank ℝ F.range by omega)
  obtain ⟨L,hL⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  refine ⟨F.range.subtype.comp J,F.range.injective_subtype.comp hJ,L.comp J,?_⟩
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hL (J x)
  exact (congrArg Subtype.val he).symm

/-- A quotient restriction of effective dimension can be lifted to an
ambient M-dimensional restriction. Its composition with Q factors through
the given quotient restriction. -/
theorem upper_effective_restriction (Q : U →ₗ[ℝ] V) (L : V →ₗ[ℝ] U)
    (hQL : Q.comp L=LinearMap.id) {M : ℕ}
    (R : (Fin (M-Module.finrank ℝ Q.ker) → ℝ) →ₗ[ℝ] V) (hR : Function.Injective R) :
    ∃ T : (Fin M → ℝ) →ₗ[ℝ] U, Function.Injective T ∧
      ∃ S : (Fin M → ℝ) →ₗ[ℝ] (Fin (M-Module.finrank ℝ Q.ker) → ℝ),
        Q.comp T=R.comp S := by
  let s := Module.finrank ℝ Q.ker
  have hq (x : V) : Q (L x)=x := LinearMap.congr_fun hQL x
  have hL : Function.Injective L := Function.LeftInverse.injective hq
  let P := L.comp R
  have hP : Function.Injective P := hL.comp hR
  let W := Q.ker ⊔ P.range
  have hd : Disjoint Q.ker P.range := by
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨v,rfl⟩
    have hz : Q (L (R v))=0 := hx
    rw [hq] at hz
    change L (R v)=0
    rw [hz,map_zero]
  have hPdim : Module.finrank ℝ P.range=M-s := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective P hP),
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hW : Module.finrank ℝ W=s+(M-s) := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq Q.ker P.range
    rw [hd.eq_bot,finrank_bot,add_zero,hPdim] at he
    exact he
  obtain ⟨E,hE⟩ := exists_coord_embedding M (show M ≤ Module.finrank ℝ W by omega)
  let T := W.subtype.comp E
  have hT : Function.Injective T := W.injective_subtype.comp hE
  have hW' : W ≤ R.range.comap Q := by
    refine sup_le (fun v hv => ?_) ?_
    · change Q v ∈ R.range
      rw [LinearMap.mem_ker.mp hv]
      exact R.range.zero_mem
    · rintro _ ⟨v,rfl⟩
      change Q (L (R v)) ∈ R.range
      exact ⟨v,(hq (R v)).symm⟩
  let Q' : (Fin M → ℝ) →ₗ[ℝ] R.range :=
    (Q.comp T).codRestrict R.range fun x => hW' (E x).property
  let E' := LinearEquiv.ofInjective R hR
  refine ⟨T,hT,E'.symm.toLinearMap.comp Q',?_⟩
  apply LinearMap.ext
  intro x
  exact (congrArg Subtype.val (E'.apply_symm_apply (Q' x))).symm

end Restriction

#print axioms lower_effective_restriction
#print axioms upper_effective_restriction

end KruskalLength
