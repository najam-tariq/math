import NT.MathematicalPhysics.Aklt.CoherentRegionLaw

open Finset Set MeasureTheory
open scoped BigOperators ENNReal

namespace AKLT.CoarseRegion

open Site FiniteTensor

variable {d r : ℕ}

abbrev HubSlots (U : Finset (Base d)) := ↥U
abbrev Eligible (U : Finset (Base d)) := ↥(eligibleChains U)
abbrev ChainSlots (d r : ℕ) := Layer r × Bool × PortIndex d

/-- All sites of a literal assembled region, with no sites left
over and no duplicated hub at a chain endpoint. -/
noncomputable def regionIndex (U : Finset (Base d)) (r : ℕ) :
    HubSlots U ⊕ (Eligible U × ChainSlots d r) ≃ Region U r := by
  classical
  let f : HubSlots U ⊕ (Eligible U × ChainSlots d r) → Region U r
    | Sum.inl x => ⟨hub x.val,(hub_mem_region U x.val).mpr x.property⟩
    | Sum.inr ⟨c,k,s,a⟩ =>
        ⟨node c.val.1 c.val.2 k s a,(node_mem_region U c.val.1 c.val.2 k s a).mpr
          ((mem_eligibleChains U c.val).mp c.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (x|⟨a,k,s,i⟩) (y|⟨b,l,t,j⟩) h
    · have h' : (hub x.val : Site d r)=hub y.val := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext (Site.hub.inj h'))
    · have h' : (hub x.val : Site d r)=node b.val.1 b.val.2 l t j := congrArg Subtype.val h
      cases h'
    · have h' : (node a.val.1 a.val.2 k s i : Site d r)=hub y.val := congrArg Subtype.val h
      cases h'
    · have h' : (node a.val.1 a.val.2 k s i : Site d r)=node b.val.1 b.val.2 l t j :=
        congrArg Subtype.val h
      obtain ⟨h₁,h₂,rfl,rfl,rfl⟩ := Site.node.inj h'
      exact congrArg (fun c : Eligible U => Sum.inr (c,k,s,i))
        (Subtype.ext (Prod.ext h₁ h₂))
  · intro v
    cases hv : v.val with
    | hub x =>
      have hx : x∈U := (hub_mem_region (r:=r) U x).mp (hv ▸ v.property)
      exact ⟨Sum.inl ⟨x,hx⟩,Subtype.ext hv.symm⟩
    | node x i k s a =>
      have hx : (x,i)∈eligibleChains U := (mem_eligibleChains U _).mpr
        ((node_mem_region U x i k s a).mp (hv ▸ v.property))
      exact ⟨Sum.inr (⟨(x,i),hx⟩,k,s,a),Subtype.ext hv.symm⟩

@[simp] theorem regionIndex_hub (U : Finset (Base d)) (r : ℕ) (x : HubSlots U) :
    (regionIndex U r (Sum.inl x)).val=hub x.val := rfl

@[simp] theorem regionIndex_node (U : Finset (Base d)) (r : ℕ)
    (c : Eligible U) (k : Layer r) (b : Bool) (a : PortIndex d) :
    (regionIndex U r (Sum.inr (c,k,b,a))).val=node c.val.1 c.val.2 k b a := rfl

abbrev HubDirections (U : Finset (Base d)) := HubSlots U → Sphere
abbrev ChainDirections (d r : ℕ) := ChainSlots d r → Sphere
abbrev InteriorDirections (U : Finset (Base d)) (r : ℕ) := Eligible U → ChainDirections d r

noncomputable def hubSphereLaw (U : Finset (Base d)) : Measure (HubDirections U) :=
  sphereProduct (HubSlots U)

noncomputable def interiorSphereLaw (U : Finset (Base d)) (r : ℕ) :
    Measure (InteriorDirections U r) := Measure.pi (fun _ => sphereProduct (ChainSlots d r))

instance hubSphereLaw_probability (U : Finset (Base d)) :
    IsProbabilityMeasure (hubSphereLaw U) := by
  unfold hubSphereLaw
  infer_instance

instance interiorSphereLaw_probability (U : Finset (Base d)) (r : ℕ) :
    IsProbabilityMeasure (interiorSphereLaw U r) := by
  unfold interiorSphereLaw
  infer_instance

noncomputable def pasteDirections (U : Finset (Base d)) (r : ℕ)
    (x : HubDirections U × InteriorDirections U r) : Directions (Region U r) :=
  fun v => Sum.elim x.1 (fun p => x.2 p.1 p.2) ((regionIndex U r).symm v)

@[simp] theorem pasteDirections_hub (U : Finset (Base d)) (r : ℕ)
    (x : HubDirections U × InteriorDirections U r) (v : HubSlots U) :
    pasteDirections U r x (regionIndex U r (Sum.inl v))=x.1 v := by
  simp [pasteDirections]

@[simp] theorem pasteDirections_node (U : Finset (Base d)) (r : ℕ)
    (x : HubDirections U × InteriorDirections U r) (c : Eligible U) (i : ChainSlots d r) :
    pasteDirections U r x (regionIndex U r (Sum.inr (c,i)))=x.2 c i := by
  simp [pasteDirections]

/-- The actual product sphere measure splits into the independent
hub coordinates and one actual product configuration per chain. -/
theorem pasteDirections_preserving (U : Finset (Base d)) (r : ℕ) :
    MeasurePreserving (pasteDirections U r)
      ((hubSphereLaw U).prod (interiorSphereLaw U r)) (sphereProduct (Region U r)) := by
  classical
  have hm : Measurable (pasteDirections U r) := by
    apply measurable_pi_lambda
    intro v
    unfold pasteDirections
    cases h : (regionIndex U r).symm v with
    | inl k => exact (measurable_pi_apply k).comp measurable_fst
    | inr k => exact (measurable_pi_apply k.2).comp ((measurable_pi_apply k.1).comp measurable_snd)
  refine ⟨hm,?_⟩
  apply (Measure.pi_eq (μ:=fun _ : Region U r => sphereUniform) ?_).symm
  intro S hS
  rw [Measure.map_apply hm (MeasurableSet.univ_pi (fun v => hS v))]
  have he :
      pasteDirections U r ⁻¹' (Set.univ.pi S) =
        (Set.univ.pi (fun v => S (regionIndex U r (Sum.inl v)))) ×ˢ
          (Set.univ.pi (fun c =>
            Set.univ.pi (fun i => S (regionIndex U r (Sum.inr (c,i)))))) := by
    ext x
    change (∀ v∈(Set.univ : Set (Region U r)), pasteDirections U r x v ∈ S v) ↔
      (∀ v∈(Set.univ : Set (HubSlots U)), x.1 v ∈ S (regionIndex U r (Sum.inl v))) ∧
      ∀ c∈(Set.univ : Set (Eligible U)), ∀ i∈(Set.univ : Set (ChainSlots d r)),
        x.2 c i ∈ S (regionIndex U r (Sum.inr (c,i)))
    simp only [Set.mem_univ,true_implies]
    constructor
    · intro h
      exact ⟨fun v => by simpa only [pasteDirections_hub] using h (regionIndex U r (Sum.inl v)),
        fun c i => by simpa only [pasteDirections_node] using h (regionIndex U r (Sum.inr (c,i)))⟩
    · rintro ⟨hH,hC⟩ v
      obtain ⟨k,rfl⟩ := (regionIndex U r).surjective v
      rcases k with v|⟨c,i⟩
      · simpa only [pasteDirections_hub] using hH v
      · simpa only [pasteDirections_node] using hC c i
  rw [he,Measure.prod_prod,hubSphereLaw,interiorSphereLaw,sphereProduct,
    Measure.pi_pi,Measure.pi_pi]
  simp only [sphereProduct,Measure.pi_pi]
  rw [← (regionIndex U r).prod_comp (fun v => sphereUniform (S v)),
    Fintype.prod_sum_type,Fintype.prod_prod_type]

noncomputable def readHubs (U : Finset (Base d)) (r : ℕ) (n : Directions (Region U r)) : HubDirections U :=
  fun v => n (regionIndex U r (Sum.inl v))

theorem measurable_readHubs (U : Finset (Base d)) (r : ℕ) : Measurable (readHubs U r) :=
  measurable_pi_lambda _ (fun v => measurable_pi_apply (regionIndex U r (Sum.inl v)))

theorem readHubs_pasteDirections (U : Finset (Base d)) (r : ℕ)
    (x : HubDirections U × InteriorDirections U r) : readHubs U r (pasteDirections U r x)=x.1 := by
  funext v
  exact pasteDirections_hub U r x v

#print axioms pasteDirections_preserving
#print axioms readHubs_pasteDirections

end AKLT.CoarseRegion
