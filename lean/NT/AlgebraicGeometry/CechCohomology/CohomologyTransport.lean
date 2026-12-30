import NT.AlgebraicGeometry.CechCohomology.OriginalZero

open Set Topology
open scoped Classical

namespace SerreFAC.Cech
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {J K X Y : Type*} [LinearOrder J] [LinearOrder K]
    [TopologicalSpace X] [TopologicalSpace Y]

structure CochainMap (U : J → Set X) (A : Set X) (V : K → Set Y) (B : Set Y) where
  map : ∀ n, cochains U A n →+ cochains V B n
  commute : ∀ n (c : cochains U A n), map (n+1) (δ c)=δ (map n c)

variable {U : J → Set X} {A : Set X} {V : K → Set Y} {B : Set Y}

def CochainMap.cyclesMap (f : CochainMap U A V B) (n : ℕ) : cycles U A n →+ cycles V B n where
  toFun := fun c => ⟨f.map n c.val,by
    change δ (f.map n c.val)=0
    rw [← f.commute,(show δ c.val=0 from c.property),map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun c d => Subtype.ext (map_add _ _ _)

theorem CochainMap.maps_boundaries (f : CochainMap U A V B) (n : ℕ) :
    boundaries U A n ≤ ((QuotientAddGroup.mk' (boundaries V B n)).comp (f.cyclesMap (n+1))).ker := by
  intro c hc
  obtain ⟨u,hu⟩ := hc
  apply (QuotientAddGroup.eq_zero_iff (f.cyclesMap (n+1) c)).mpr
  refine ⟨f.map n u,?_⟩
  change δ (f.map n u)=f.map (n+1) c.val
  rw [← f.commute,show δ u=c.val from hu]

def CochainMap.onH (f : CochainMap U A V B) (n : ℕ) : Hpos U A n →+ Hpos V B n :=
  QuotientAddGroup.lift (boundaries U A n)
    ((QuotientAddGroup.mk' (boundaries V B n)).comp (f.cyclesMap (n+1))) (f.maps_boundaries n)

theorem CochainMap.onH_rep (f : CochainMap U A V B) (n : ℕ) (c : cycles U A (n+1)) :
    f.onH n (QuotientAddGroup.mk' (boundaries U A n) c)=
      QuotientAddGroup.mk' (boundaries V B n) (f.cyclesMap (n+1) c) := rfl

theorem CochainMap.onH_bijective (f : CochainMap U A V B)
    (hf : ∀ n, Function.Bijective (f.map n)) (n : ℕ) :
    Function.Bijective (f.onH n) := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff]
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U A n) z
    have h : f.onH n (QuotientAddGroup.mk' (boundaries U A n) c)=0 := hz
    rw [f.onH_rep] at h
    obtain ⟨w,hw⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨v,hv⟩ := (hf n).surjective w
    apply (QuotientAddGroup.eq_zero_iff c).mpr
    refine ⟨v,(hf (n+1)).injective ?_⟩
    change f.map (n+1) (δ v)=f.map (n+1) c.val
    rw [f.commute,hv]
    exact hw
  · intro z
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries V B n) z
    obtain ⟨v,hv⟩ := (hf (n+1)).surjective c.val
    have h : δ v=0 := (hf (n+2)).injective (by rw [f.commute,hv,
      (show δ c.val=0 from c.property),map_zero])
    refine ⟨QuotientAddGroup.mk' (boundaries U A n) ⟨v,h⟩,?_⟩
    rw [f.onH_rep]
    exact congrArg (QuotientAddGroup.mk' (boundaries V B n)) (Subtype.ext hv)

def CochainMap.equivH (f : CochainMap U A V B)
    (hf : ∀ n, Function.Bijective (f.map n)) (n : ℕ) :
    Hpos U A n ≃+ Hpos V B n := AddEquiv.ofBijective (f.onH n) (f.onH_bijective hf n)

def embedding_equivH {f : X → Y} (hf : IsEmbedding f) {U : K → Set Y} {A : Set Y}
    (hA : A⊆range f) (n : ℕ) : Hpos U A n ≃+ Hpos (pullCover f U) (f ⁻¹' A) n :=
  CochainMap.equivH ⟨fun _ => readEmbedding hf hA,fun _ c => readEmbedding_d hf hA c⟩
    (readEmbedding_bijective hf hA) n

def indices_equivH (e : J ↪o K) {U : K → Set X} {A : Set X}
    (hU : NullOffRange e U A) (n : ℕ) : Hpos U A n ≃+ Hpos (U ∘ e) A n :=
  CochainMap.equivH ⟨fun _ => forgetIndices e,fun _ c => forgetIndices_d e c⟩
    (fun n => ⟨forgetIndices_inj e hU n,forgetIndices_surj e U A n⟩) n

#print axioms CochainMap.onH_bijective
#print axioms embedding_equivH
#print axioms indices_equivH

end
end SerreFAC.Cech
