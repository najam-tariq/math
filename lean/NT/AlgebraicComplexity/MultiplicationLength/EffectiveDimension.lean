import NT.AlgebraicComplexity.MultiplicationLength.LinearReduction
import NT.AlgebraicComplexity.MultiplicationLength.RestrictionGeometry

namespace KruskalLength

open LinearMap Submodule Set
open scoped BigOperators

section InjectiveRestrictions

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]

/-- The same allowable restrictions, parametrized as injective linear maps
out of the specified coordinate space. -/
def restrictionScores (X : ι → κ → Ω → ℝ) (M : ℕ) : Set ℕ :=
  {n | ∃ T : (Fin M → ℝ) →ₗ[ℝ] (ι → ℝ), Function.Injective T ∧
    lengthScore (arrayOutput (pull X T))=n}

theorem restrictionLength_eq_sInf_restrictionScores (X : ι → κ → Ω → ℝ) (M : ℕ) :
    restrictionLength (μ := Fin M) X = sInf (restrictionScores X M) := by
  unfold restrictionLength restrictionScores
  congr 1
  ext n
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨fromCoords T,(fromCoords_injective_iff T).mpr hT,?_⟩
    have he : pull X (fromCoords T) = compress X T := by
      unfold pull
      congr 1
      funext i
      exact fromCoords_single T i
    rw [he,h]
  · rintro ⟨T,hT,h⟩
    let S (i : Fin M) := T (Pi.single i 1)
    have hS : fromCoords S=T := by
      apply LinearMap.ext
      intro v
      rw [fromCoords_apply]
      conv_rhs => rw [← coord_sum v,map_sum]
      simp [S,map_smul]
    refine ⟨S,(fromCoords_injective_iff S).mp (hS.symm ▸ hT),h⟩

theorem restrictionScores_nonempty (X : ι → κ → Ω → ℝ) {M : ℕ}
    (hM : M ≤ Fintype.card ι) : (restrictionScores X M).Nonempty := by
  obtain ⟨T,hT⟩ := exists_coord_embedding (V := ι → ℝ) M
    (by simpa [Module.finrank_fintype_fun_eq_card] using hM)
  exact ⟨_,T,hT,rfl⟩

end InjectiveRestrictions

section Split

variable {ι κ Ω τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq τ]

omit [Fintype κ] in
/-- If Q presents the effective input space and L is a section, the ambient
outputs are obtained from the effective outputs by substituting Q. -/
theorem pull_effective_back (X : ι → κ → Ω → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (τ → ℝ))
    (L : (τ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hQL : Q.comp L=LinearMap.id)
    (hker : Q.ker=(firstFlatten X).ker) : pull (pull X L) Q=X := by
  apply firstFlatten_injective
  apply LinearMap.ext
  intro u
  rw [firstFlatten_pull,firstFlatten_pull]
  have he : L (Q u)-u ∈ Q.ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    change (Q.comp L) (Q u)-Q u=0
    simp [hQL]
  rw [hker,LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact he

/-- Deleting the common first-input kernel preserves multiplication length. -/
theorem length_effective (X : ι → κ → Ω → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (τ → ℝ))
    (L : (τ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hQL : Q.comp L=LinearMap.id)
    (hker : Q.ker=(firstFlatten X).ker) :
    lengthScore (arrayOutput X) = lengthScore (arrayOutput (pull X L)) := by
  classical
  apply le_antisymm
  · have he := length_pull_le (pull X L) Q
    rwa [pull_effective_back X Q L hQL hker] at he
  · exact length_pull_le X L

private theorem minimum_compare {A B : Set ℕ} (hB : B.Nonempty)
    (h : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) : sInf A ≤ sInf B := by
  obtain ⟨a,ha,hab⟩ := h _ (Nat.sInf_mem hB)
  exact (Nat.sInf_le ha).trans hab

/-- The original minimum over M-dimensional restrictions is exactly the
minimum over restrictions of dimension M minus the common kernel dimension
in the effective space. Natural subtraction includes the zero case. -/
theorem restrictionLength_effective (X : ι → κ → Ω → ℝ) (Q : (ι → ℝ) →ₗ[ℝ] (τ → ℝ))
    (L : (τ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hQL : Q.comp L=LinearMap.id)
    (hker : Q.ker=(firstFlatten X).ker) {M : ℕ} (hM : M ≤ Fintype.card ι) :
    restrictionLength (μ := Fin M) X =
      restrictionLength (μ := Fin (M-Module.finrank ℝ Q.ker)) (pull X L) := by
  classical
  let d := M-Module.finrank ℝ Q.ker
  let Y := pull X L
  have hY : pull Y Q=X := pull_effective_back X Q L hQL hker
  have hQ : Function.Surjective Q := fun u => ⟨L u,LinearMap.congr_fun hQL u⟩
  have hrank := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrank
  have hd : d ≤ Fintype.card τ := by dsimp [d]; omega
  rw [restrictionLength_eq_sInf_restrictionScores,restrictionLength_eq_sInf_restrictionScores]
  change sInf (restrictionScores X M)=sInf (restrictionScores Y d)
  apply le_antisymm
  · apply minimum_compare (restrictionScores_nonempty Y hd)
    rintro _ ⟨R,hR,rfl⟩
    obtain ⟨T,hT,S,hTS⟩ := upper_effective_restriction Q L hQL R hR
    refine ⟨_,⟨T,hT,rfl⟩,?_⟩
    have he : pull X T=pull (pull Y R) S := by
      rw [← hY,pull_comp,hTS,← pull_comp]
    rw [he]
    exact length_pull_le (pull Y R) S
  · apply minimum_compare (restrictionScores_nonempty X hM)
    rintro _ ⟨T,hT,rfl⟩
    obtain ⟨R,hR,S,hRS⟩ := lower_effective_restriction Q T hT
    refine ⟨_,⟨R,hR,rfl⟩,?_⟩
    have he : pull Y R=pull (pull X T) S := by
      rw [hRS,← pull_comp,← pull_comp,hY]
    rw [he]
    exact length_pull_le (pull X T) S

end Split

section EffectiveCoordinates

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]

theorem effective_input_quotient (X : ι → κ → Ω → ℝ) :
    ∃ d : ℕ, ∃ Y : Fin d → κ → Ω → ℝ,
      d+Module.finrank ℝ (firstFlatten X).ker=Fintype.card ι ∧
      Function.Injective (firstFlatten Y) ∧
      lengthScore (arrayOutput X)=lengthScore (arrayOutput Y) ∧
      ∀ M : ℕ, M ≤ Fintype.card ι →
        restrictionLength (μ := Fin M) X =
        restrictionLength (μ := Fin (M-Module.finrank ℝ (firstFlatten X).ker)) Y := by
  classical
  let F := firstFlatten X
  let d := Module.finrank ℝ F.range
  let e : F.range ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ F.range).equivFun
  let Q := e.toLinearMap.comp F.rangeRestrict
  have hQ : Function.Surjective Q :=
    e.surjective.comp (LinearMap.range_eq_top.mp F.range_rangeRestrict)
  obtain ⟨L,hQL⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hQ)
  have hker : Q.ker=F.ker := by
    ext x
    simp only [LinearMap.mem_ker,Q,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff,Subtype.ext_iff,Submodule.coe_zero]
    rfl
  have hdim := F.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hY : Function.Injective (firstFlatten (pull X L)) := by
    intro u v h
    rw [firstFlatten_pull,firstFlatten_pull] at h
    have he : L (u-v) ∈ F.ker := by
      apply LinearMap.mem_ker.mpr
      change firstFlatten X (L (u-v))=0
      rw [map_sub,map_sub,h,sub_self]
    have hz := LinearMap.mem_ker.mp (hker.symm ▸ he)
    rw [← LinearMap.comp_apply,hQL,LinearMap.id_apply] at hz
    exact sub_eq_zero.mp hz
  refine ⟨d,pull X L,hdim,hY,length_effective X Q L hQL hker,?_⟩
  intro M hM
  have he := restrictionLength_effective X Q L hQL hker hM
  rwa [hker] at he

theorem restrictionLength_zero_width (X : ι → κ → Ω → ℝ) :
    restrictionLength (μ := Fin 0) X=0 := by
  apply restrictionLength_eq_zero_of_compress_zero (T := (0 : Fin 0 → ι → ℝ))
  · rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i

theorem restrictionLength_eq_zero_of_large_kernel (X : ι → κ → Ω → ℝ) {M : ℕ}
    (hM : M ≤ Fintype.card ι) (hK : M ≤ Module.finrank ℝ (firstFlatten X).ker) :
    restrictionLength (μ := Fin M) X=0 := by
  obtain ⟨d,Y,_,_,_,h⟩ := effective_input_quotient X
  rw [h M hM,Nat.sub_eq_zero_of_le hK,restrictionLength_zero_width]

/-- The effective offset is I - max(M,s). This is a dimension identity,
not a proof of the separate length theorem in the nondegenerate case. -/
theorem effective_offset (I M s d : ℕ) (h : d+s=I) :
    d-(M-s)=I-max M s := by omega

end EffectiveCoordinates

#print axioms restrictionLength_effective
#print axioms effective_input_quotient
#print axioms effective_offset
#print axioms restrictionLength_eq_zero_of_large_kernel

end KruskalLength
