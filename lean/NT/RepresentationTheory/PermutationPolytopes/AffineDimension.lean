import NT.RepresentationTheory.PermutationPolytopes.PermutationOperators
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace PermutationPolytope

open scoped BigOperators
open Finset Module

noncomputable section

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]

def augmentation (R : Type*) [CommSemiring R] (G : Type*) [Fintype G] :
    (G → R) →ₗ[R] R where
  toFun a := ∑ g, a g
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by intro s a; simp [smul_eq_mul,Finset.mul_sum]

def entryMap (R : Type*) [CommSemiring R] : (G → R) →ₗ[R] (Y × Y → R) where
  toFun a xy := combinedEntry R a xy.1 xy.2
  map_add' := by intro a b; funext xy; simp [combinedEntry,add_mul,Finset.sum_add_distrib]
  map_smul' := by intro s a; funext xy; simp [combinedEntry,smul_eq_mul,Finset.mul_sum,mul_assoc]

def augmentedMap (R : Type*) [CommSemiring R] : (G → R) →ₗ[R] (R × (Y × Y → R)) :=
  (augmentation R G).prod (entryMap R)

theorem mem_augmentedKernel (R : Type*) [CommSemiring R] (a : G → R) :
    a ∈ (augmentedMap (Y:=Y) R).ker ↔
      (∑ g, a g)=0 ∧ ∀ x y : Y, combinedEntry R a x y=0 := by
  change ((∑ g, a g), (fun xy : Y × Y => combinedEntry R a xy.1 xy.2)) = (0,0) ↔ _
  rw [Prod.mk.injEq]
  simp [funext_iff,Prod.forall]

theorem entryMap_single [DecidableEq G] (R : Type*) [CommSemiring R] (g : G) :
    entryMap (Y:=Y) R (Pi.single (M:=fun _ : G => R) g (1:R)) =
      (fun xy => entry R g xy.1 xy.2) := by
  classical
  funext xy
  change (∑ h : G, Pi.single (M:=fun _ : G => R) g (1:R) h*entry R h xy.1 xy.2)=_
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hn
    simp [Pi.single_eq_of_ne hn]
  · simp

def differenceMap (R : Type*) [CommSemiring R] :
    (augmentation R G).ker →ₗ[R] (Y × Y → R) :=
  (entryMap R).comp (augmentation R G).ker.subtype

/-- The direction of the actual affine span of permutation matrices
equals the image of coefficient combinations of total weight zero. -/
theorem differenceMap_range (R : Type*) [CommRing R] :
    (differenceMap (G:=G) (Y:=Y) R).range =
      vectorSpan R (Set.range (fun g : G => fun xy : Y×Y => entry R g xy.1 xy.2)) := by
  classical
  let points (g : G) (xy : Y×Y) := entry R g xy.1 xy.2
  apply le_antisymm
  · rintro v ⟨a,rfl⟩
    have h : (∑ g, a.val g)=0 := a.property
    have hEq : differenceMap R a = (univ : Finset G).weightedVSub points a.val := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ h (points 0),
        Finset.weightedVSubOfPoint_apply]
      funext xy
      simp only [Finset.sum_apply,Pi.smul_apply,vsub_eq_sub,Pi.sub_apply,smul_eq_mul]
      change (∑ g, a.val g*points g xy)= ∑ g, a.val g*(points g xy-points 0 xy)
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h,zero_mul,sub_zero]
    rw [hEq]
    exact weightedVSub_mem_vectorSpan h points
  · rw [vectorSpan_range_eq_span_range_vsub_right R points 0]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    let u (t : G) : G → R := Pi.single (M:=fun _ : G => R) t (1:R)
    have hu (t : G) : augmentation R G (u t)=1 := by
      change (∑ j, u t j)=_
      rw [Finset.sum_eq_single t]
      · simp [u]
      · intro j _ hn
        simp [u,Pi.single_eq_of_ne hn]
      · simp
    refine ⟨⟨u g-u 0,?_⟩,?_⟩
    · rw [LinearMap.mem_ker,map_sub,hu,hu,sub_self]
    · change entryMap R (u g-u 0)=points g-points 0
      rw [map_sub,entryMap_single,entryMap_single]

def representationPolytopeDim : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range (fun g : G => fun xy : Y×Y => entry ℝ g xy.1 xy.2)))

private def augmentationKernelEquiv (R : Type*) [Field R] :
    (differenceMap (G:=G) (Y:=Y) R).ker ≃ₗ[R] (augmentedMap (G:=G) (Y:=Y) R).ker where
  toFun a := ⟨a.val.val,mem_augmentedKernel R _ |>.mpr
    ⟨a.val.property,fun x y => congrFun a.property (x,y)⟩⟩
  invFun a := by
    have h := (mem_augmentedKernel (Y:=Y) R a.val).mp a.property
    exact ⟨⟨a.val,h.1⟩,funext fun xy => h.2 xy.1 xy.2⟩
  left_inv a := rfl
  right_inv a := rfl
  map_add' a b := rfl
  map_smul' s a := rfl

theorem real_dimension_add_ker [Fintype Y] :
    representationPolytopeDim (G:=G) (Y:=Y)+Module.finrank ℝ (augmentedMap (G:=G) (Y:=Y) ℝ).ker+1 =
      Fintype.card G := by
  classical
  have h₁ := LinearMap.finrank_range_add_finrank_ker (differenceMap (G:=G) (Y:=Y) ℝ)
  rw [differenceMap_range,LinearEquiv.finrank_eq (augmentationKernelEquiv (G:=G) (Y:=Y) ℝ)] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (augmentation ℝ G)
  have htop : (augmentation ℝ G).range=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨Pi.single (M:=fun _ : G => ℝ) 0 a,?_⟩
    change (∑ i : G, Pi.single (M:=fun _ : G => ℝ) 0 a i)=a
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hn
      simp [Pi.single_eq_of_ne hn]
    · simp
  rw [htop,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at h₂
  unfold representationPolytopeDim
  omega

variable [DecidableEq Y]

private theorem complex_augKernel_iff (a : G → ℂ) :
    a ∈ (augmentedMap (Y:=Y) ℂ).ker ↔
      (Complex.re ∘ a) ∈ (augmentedMap (Y:=Y) ℝ).ker ∧
      (Complex.im ∘ a) ∈ (augmentedMap (Y:=Y) ℝ).ker := by
  simp only [mem_augmentedKernel,combinedEntry_complex_zero_iff,forall_and]
  have hsum : (∑ g, a g)=0 ↔ (∑ g, (Complex.re ∘ a) g)=0 ∧ (∑ g, (Complex.im ∘ a) g)=0 := by
    rw [Complex.ext_iff,Complex.re_sum,Complex.im_sum,Complex.zero_re,Complex.zero_im]
    rfl
  rw [hsum]
  tauto

private def real_complex_ker_equiv :
    (augmentedMap (G:=G) (Y:=Y) ℂ).ker ≃ₗ[ℝ]
    ((augmentedMap (G:=G) (Y:=Y) ℝ).ker × (augmentedMap (G:=G) (Y:=Y) ℝ).ker) where
  toFun a :=
    let h := (complex_augKernel_iff (Y:=Y) a.val).mp a.property
    (⟨Complex.re ∘ a.val,h.1⟩,⟨Complex.im ∘ a.val,h.2⟩)
  invFun a :=
    ⟨fun g => ⟨a.1.val g,a.2.val g⟩,
      (complex_augKernel_iff (Y:=Y) _).mpr ⟨a.1.property,a.2.property⟩⟩
  left_inv := by intro a; rfl
  right_inv := by intro a; rfl
  map_add' := by intro a b; rfl
  map_smul' := by
    intro s a
    apply Prod.ext
    · apply Subtype.ext
      funext g
      change Complex.re ((s:ℂ)*a.val g)=s*Complex.re (a.val g)
      simp [Complex.mul_re]
    · apply Subtype.ext
      funext g
      change Complex.im ((s:ℂ)*a.val g)=s*Complex.im (a.val g)
      simp [Complex.mul_im]

theorem real_complex_ker_finrank [Fintype Y] :
    Module.finrank ℝ (augmentedMap (G:=G) (Y:=Y) ℝ).ker =
      Module.finrank ℂ (augmentedMap (G:=G) (Y:=Y) ℂ).ker := by
  have he := LinearEquiv.finrank_eq (real_complex_ker_equiv (G:=G) (Y:=Y))
  rw [Module.finrank_prod] at he
  change Module.finrank ℝ (augmentedMap (G:=G) (Y:=Y) ℂ).ker = _ at he
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex] at he
  omega

#print axioms real_dimension_add_ker
#print axioms real_complex_ker_finrank

end
end PermutationPolytope
