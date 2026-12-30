import NT.AlgebraicGeometry.CechCohomology.MonoRefinement

open Set Topology
open scoped Classical

namespace SerreFAC.Cech
noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

variable {J K : Type} [LinearOrder J] [LinearOrder K]
variable {X : Type} [TopologicalSpace X]

theorem monoH_restrict (F : MonoRules X) {U : J → Set X} {V : K → Set X}
    (r : MonoParent V U) {A B : Set X} (h : A⊆B) (n : ℕ) (z : Hpos U B n) :
    Hrestrict h n ((monoChain F r B).onH n z)=
      (monoChain F r A).onH n (Hrestrict h n z) := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U B n) z
  rw [Hrestrict_rep,CochainMap.onH_rep,Hrestrict_rep,CochainMap.onH_rep]
  congr 1
  exact Subtype.ext (monoPull_restrict r h c.val)

variable {Y : Type} [TopologicalSpace Y]

def MonoParent.preimage {U : J → Set Y} {V : K → Set Y}
    (r : MonoParent V U) (f : X → Y) : MonoParent (pullCover f V) (pullCover f U) :=
  ⟨⟨r.val.label,fun k => preimage_mono (r.val.subset k)⟩, r.property⟩

theorem readEmbedding_value {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {A : Set Y}
    (hA : A⊆range f) {n : ℕ} (c : cochains U A n) (t : Tuple J n)
    (x : ↥(domain (pullCover f U) t∩f ⁻¹' A)) :
    readEmbedding hf hA c t x=c t ⟨f x.val,x.property⟩ := rfl

theorem readEmbedding_pull {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {V : K → Set Y}
    (r : MonoParent V U) {A : Set Y} (hA : A⊆range f) {n : ℕ} (c : cochains U A n) :
    readEmbedding hf hA (monoPull r A n c)=
      monoPull (r.preimage f) (f ⁻¹' A) n (readEmbedding hf hA c) := by
  apply cochain_ext
  intro t x
  rw [readEmbedding_value]
  by_cases hh : StrictMono (r.val.label ∘ t.val)
  · rw [monoPull_pos r _ _ hh,monoPull_pos (r.preimage f) _ _ hh,readEmbedding_value]
    rfl
  · rw [monoPull_neg r _ _ hh,monoPull_neg (r.preimage f) _ _ hh]

theorem embeddingH_pull (FX : MonoRules X) (FY : MonoRules Y)
    {f : X → Y} (hf : IsEmbedding f) {U : J → Set Y} {V : K → Set Y}
    (r : MonoParent V U) {A : Set Y} (hA : A⊆range f) (n : ℕ) (z : Hpos U A n) :
    embedding_equivH hf hA n ((monoChain FY r A).onH n z) =
      (monoChain FX (r.preimage f) (f ⁻¹' A)).onH n (embedding_equivH hf hA n z) := by
  let EU : CochainMap U A (pullCover f U) (f ⁻¹' A) :=
    ⟨fun _ => readEmbedding hf hA,fun _ c => readEmbedding_d hf hA c⟩
  let EV : CochainMap V A (pullCover f V) (f ⁻¹' A) :=
    ⟨fun _ => readEmbedding hf hA,fun _ c => readEmbedding_d hf hA c⟩
  change EV.onH n ((monoChain FY r A).onH n z) =
    (monoChain FX (r.preimage f) (f ⁻¹' A)).onH n (EU.onH n z)
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U A n) z
  simp only [CochainMap.onH_rep]
  congr 1
  exact Subtype.ext (readEmbedding_pull hf r hA c.val)

variable {J₀ K₀ : Type} [LinearOrder J₀] [LinearOrder K₀]

def indexRead {U : J → Set X} {U₀ : J₀ → Set X} (e : J₀ ↪o J) (he : U₀=U∘e)
    (A : Set X) (n : ℕ) : cochains U A n →+ cochains U₀ A n :=
  match U₀,he with
  | _,rfl => forgetIndices e

theorem indexRead_value {U : J → Set X} {U₀ : J₀ → Set X} (e : J₀ ↪o J) (he : U₀=U∘e)
    {A : Set X} {n : ℕ} (c : cochains U A n) (t : Tuple J₀ n) (x : ↥(domain U₀ t∩A)) :
    indexRead e he A n c t x = c (mapTuple e t)
      ⟨x.val,fun i => by
        change x.val∈(U ∘ e) (t.val i)
        rw [← he]
        exact x.property.1 i,x.property.2⟩ := by
  subst U₀
  rfl

def indexChain {U : J → Set X} {U₀ : J₀ → Set X} (e : J₀ ↪o J) (he : U₀=U∘e)
    (A : Set X) : CochainMap U A U₀ A :=
  ⟨indexRead e he A,fun n c => by subst U₀; exact forgetIndices_d e c⟩

def indexEquiv {U : J → Set X} {U₀ : J₀ → Set X} (e : J₀ ↪o J) (he : U₀=U∘e)
    {A : Set X} (h : NullOffRange e U A) (n : ℕ) : Hpos U A n ≃+ Hpos U₀ A n :=
  (indexChain e he A).equivH (fun k => by
    subst U₀
    exact ⟨forgetIndices_inj e h k,forgetIndices_surj e U A k⟩) n

theorem indexRead_pull {U : J → Set X} {V : K → Set X} {U₀ : J₀ → Set X} {V₀ : K₀ → Set X}
    (e : J₀ ↪o J) (f : K₀ ↪o K) (he : U₀=U∘e) (hf : V₀=V∘f)
    (r : MonoParent V U) (p : MonoParent V₀ U₀)
    (hs : ∀ i, r.val.label (f i)=e (p.val.label i))
    {A : Set X} {n : ℕ} (c : cochains U A n) :
    indexRead f hf A n (monoPull r A n c)=monoPull p A n (indexRead e he A n c) := by
  apply cochain_ext
  intro t x
  rw [indexRead_value]
  have H : (r.val.label ∘ (mapTuple f t).val) = e ∘ (p.val.label ∘ t.val) :=
    funext fun i => hs (t.val i)
  have Hs : StrictMono (r.val.label ∘ (mapTuple f t).val) ↔ StrictMono (p.val.label ∘ t.val) := by
    rw [H]
    exact ⟨fun h _ _ hi => e.lt_iff_lt.mp (h hi),fun h => e.strictMono.comp h⟩
  by_cases ht : StrictMono (p.val.label ∘ t.val)
  · rw [monoPull_pos _ _ _ (Hs.mpr ht),monoPull_pos _ _ _ ht,indexRead_value]
    exact eval_tuple_eq c (Subtype.ext H) rfl
  · rw [monoPull_neg _ _ _ (mt Hs.mp ht),monoPull_neg _ _ _ ht]

theorem indexH_pull (F : MonoRules X)
    {U : J → Set X} {V : K → Set X} {U₀ : J₀ → Set X} {V₀ : K₀ → Set X}
    (e : J₀ ↪o J) (f : K₀ ↪o K) (he : U₀=U∘e) (hf : V₀=V∘f)
    (r : MonoParent V U) (p : MonoParent V₀ U₀)
    (hs : ∀ i, r.val.label (f i)=e (p.val.label i))
    {A : Set X} (hE : NullOffRange e U A) (hF : NullOffRange f V A) (n : ℕ) (z : Hpos U A n) :
    indexEquiv f hf hF n ((monoChain F r A).onH n z) =
      (monoChain F p A).onH n (indexEquiv e he hE n z) := by
  change (indexChain f hf A).onH n ((monoChain F r A).onH n z) =
    (monoChain F p A).onH n ((indexChain e he A).onH n z)
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries U A n) z
  simp only [CochainMap.onH_rep]
  congr 1
  exact Subtype.ext (indexRead_pull e f he hf r p hs c.val)

#print axioms monoH_restrict
#print axioms embeddingH_pull
#print axioms indexH_pull

end
end SerreFAC.Cech
