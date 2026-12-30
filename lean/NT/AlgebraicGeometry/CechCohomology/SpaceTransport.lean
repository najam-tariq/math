import NT.AlgebraicGeometry.CechCohomology.CechComplex
import NT.AlgebraicGeometry.CechCohomology.PairSpace

open Set Topology
open scoped Classical

namespace SerreFAC.Cech
noncomputable section

variable {J X Y : Type*} [LinearOrder J] [TopologicalSpace X] [TopologicalSpace Y]

def pullCover (f : X → Y) (U : J → Set Y) : J → Set X := fun j => f ⁻¹' U j

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem pulled_domain (f : X → Y) (U : J → Set Y) (A : Set Y) {n : ℕ} (t : Tuple J n) :
    domain (pullCover f U) t ∩ f ⁻¹' A = f ⁻¹' (domain U t ∩ A) := rfl

def readEmbedding {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {A : Set Y}
    (hA : A⊆range f) {n : ℕ} : cochains U A n →+ cochains (pullCover f U) (f ⁻¹' A) n where
  toFun := fun c t => let e := hf.homeomorphOfSubsetRange (inter_subset_right.trans hA : domain U t∩A⊆range f)
    LocallyConstant.comap ⟨e,e.continuous⟩ (c t)
  map_zero' := rfl
  map_add' := by intros; rfl

theorem readEmbedding_bijective {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {A : Set Y}
    (hA : A⊆range f) (n : ℕ) : Function.Bijective (readEmbedding hf (U := U) hA (n := n)) := by
  let e (t : Tuple J n) :=
    hf.homeomorphOfSubsetRange (inter_subset_right.trans hA : domain U t∩A⊆range f)
  constructor
  · intro c d h
    apply cochain_ext
    intro t x
    have he := DFunLike.congr_fun (congrFun h t) ((e t).symm x)
    change c t (e t ((e t).symm x))=d t (e t ((e t).symm x)) at he
    simpa only [Homeomorph.apply_symm_apply] using he
  · intro c
    let v : cochains U A n := fun t => LocallyConstant.comap ⟨(e t).symm,(e t).symm.continuous⟩ (c t)
    refine ⟨v,cochain_ext fun t x => ?_⟩
    change c t ((e t).symm (e t x))=c t x
    rw [Homeomorph.symm_apply_apply]

theorem readEmbedding_d {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {A : Set Y}
    (hA : A⊆range f) {n : ℕ} (c : cochains U A n) :
    readEmbedding hf hA (δ c)=δ (readEmbedding hf hA c) := by
  apply cochain_ext
  intro t x
  change δ c t _ = δ (readEmbedding hf hA c) t x
  simp only [δ_value]
  rfl

theorem embedding_exact {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {A : Set Y}
    (hA : A⊆range f) (n : ℕ) :
    AllExact U A n ↔ AllExact (pullCover f U) (f ⁻¹' A) n := by
  constructor
  · intro h c hc
    obtain ⟨d,hd⟩ := (readEmbedding_bijective hf hA (U := U) (n+1)).surjective c
    have hd' : δ d=0 := by
      apply (readEmbedding_bijective hf hA (U := U) (n+2)).injective
      rw [readEmbedding_d,hd,hc,map_zero]
    obtain ⟨u,hu⟩ := h _ hd'
    exact ⟨readEmbedding hf hA u,by rw [← readEmbedding_d,hu,hd]⟩
  · intro h c hc
    have hc' : δ (readEmbedding hf hA c)=0 := by rw [← readEmbedding_d,hc,map_zero]
    obtain ⟨u,hu⟩ := h _ hc'
    obtain ⟨v,hv⟩ := (readEmbedding_bijective hf hA (U := U) n).surjective u
    exact ⟨v,(readEmbedding_bijective hf hA (U := U) (n+1)).injective (by rw [readEmbedding_d,hv,hu])⟩

#print axioms embedding_exact

end
end SerreFAC.Cech

namespace SerreFAC.PairSpace
noncomputable section

variable {I : Type*} [LinearOrder I] {Y : Type*} [TopologicalSpace Y] {D : Regions Y}

theorem point_range (e : Edge I) : range (point (D := D) e)=whole e := by
  exact Set.image_univ.symm

theorem point_embedding (e : Edge I) : IsOpenEmbedding (point (D := D) e) := by
  have hi : Function.Injective (point (D := D) e) := by
    intro x y h
    cases h
    rfl
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_point e) hi
    (fun _ hs => block_open e hs)

end
end SerreFAC.PairSpace
