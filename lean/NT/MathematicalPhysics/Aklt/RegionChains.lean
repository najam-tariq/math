import NT.MathematicalPhysics.Aklt.CoarseBox

open Finset
open scoped BigOperators Matrix

namespace AKLT.CoarseRegion

open Site FiniteTensor ManySite

variable {d r : ℕ}

abbrev ChainKey (d : ℕ) := Base d × Axis d

noncomputable def eligibleChains (U : Finset (Base d)) : Finset (ChainKey d) := by
  classical
  exact (U ×ˢ univ).filter (fun c => c.1+unit c.2∈U)

theorem mem_eligibleChains (U : Finset (Base d)) (c : ChainKey d) :
    c∈eligibleChains U ↔ c.1∈U ∧ c.1+unit c.2∈U := by
  classical
  simp [eligibleChains]

def siteChain : Site d r → Option (ChainKey d)
  | hub _ => none
  | node x i _ _ _ => some (x,i)

def chainNodeEmbedding (c : ChainKey d) :
    (Layer r × Bool × PortIndex d) ↪ Site d r where
  toFun v := node c.1 c.2 v.1 v.2.1 v.2.2
  inj' := by
    rintro ⟨a,b,c'⟩ ⟨x,y,z⟩ h
    obtain ⟨_,_,rfl,rfl,rfl⟩ := Site.node.inj h
    rfl

noncomputable def chainNodes (c : ChainKey d) : Finset (Site d r) :=
  univ.map (chainNodeEmbedding c)

theorem mem_chainNodes (c : ChainKey d) (v : Site d r) :
    v∈chainNodes c ↔ siteChain v=some c := by
  classical
  cases v with
  | hub x => simp [chainNodes,Finset.mem_map,chainNodeEmbedding,siteChain]
  | node x i k s a =>
    simp [chainNodes,Finset.mem_map,chainNodeEmbedding,siteChain]
    exact ⟨fun h => (Prod.ext h.1 h.2).symm,fun h =>
      ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩⟩

theorem chainNodes_pairwise_disjoint :
    Pairwise (fun a b : ChainKey d => Disjoint (chainNodes (r:=r) a) (chainNodes b)) := by
  intro a b hab
  apply Finset.disjoint_left.mpr
  intro v ha hb
  exact hab (Option.some.inj (((mem_chainNodes a v).mp ha).symm.trans ((mem_chainNodes b v).mp hb)))

noncomputable def regionPartition (U : Finset (Base d)) (r : ℕ) : Finset (Site d r) := by
  classical
  exact (U.map (hubEmbedding d r)) ∪ (eligibleChains U).biUnion chainNodes

/-- The retained sites are exactly the disjoint hubs and complete
interiors of eligible chains. Unfinished chains contribute none of
their sites at the boundary. -/
theorem region_eq_hubs_union_chains (U : Finset (Base d)) :
    region (r:=r) U = regionPartition U r := by
  classical
  ext v
  rw [regionPartition,mem_union,mem_biUnion]
  cases v with
  | hub x => simp [hub_mem_region,hubEmbedding,mem_chainNodes,siteChain]
  | node x i k s a =>
    simp [node_mem_region,mem_map,hubEmbedding,mem_chainNodes,siteChain,mem_eligibleChains]

/-- Both endpoints of an actual edge carry the same chain key
whenever neither endpoint is a hub. -/
theorem adjacent_siteChain_agree {u v : Site d r} (h : (lattice d r).Adj u v)
    {a b : ChainKey d} (ha : siteChain u=some a) (hb : siteChain v=some b) : a=b := by
  cases u with
  | hub x => simp [siteChain] at ha
  | node x i k s l =>
    cases v with
    | hub y => simp [siteChain] at hb
    | node y j p t m =>
      change Adj (node x i k s l) (node y j p t m) at h
      have he : (x,i)=(y,j) := Prod.ext h.1 h.2.1
      have h₁ : (x,i)=a := Option.some.inj ha
      have h₂ : (y,j)=b := Option.some.inj hb
      exact h₁.symm.trans (he.trans h₂)

def bondChain (U : Finset (Base d)) (e : ManySite.Bond (Region U r)) : Option (ChainKey d) :=
  (siteChain e.lo.val).or (siteChain e.hi.val)

/-- Each retained physical bond belongs to an eligible chain.
The only bonds touching a hub join it to the end of that chain. -/
theorem bondChain_is_eligible (U : Finset (Base d)) (e : ManySite.Bond (Region U r))
    (he : e∈internalBonds U r) : ∃ c ∈ eligibleChains U, bondChain U e=some c := by
  have hadj := (internalBonds_spec U e).mp he
  have hL := e.lo.property
  have hR := e.hi.property
  cases hlo : e.lo.val with
  | hub x =>
    cases hhi : e.hi.val with
    | hub y =>
      rw [hlo,hhi] at hadj
      exact False.elim hadj
    | node y i k s a =>
      have hh : node y i k s a ∈ region U := hhi ▸ hR
      refine ⟨(y,i),(mem_eligibleChains U (y,i)).mpr ((node_mem_region U y i k s a).mp hh),?_⟩
      simp [bondChain,hlo,hhi,siteChain]
  | node x i k s a =>
    have hh : node x i k s a ∈ region U := hlo ▸ hL
    refine ⟨(x,i),(mem_eligibleChains U (x,i)).mpr ((node_mem_region U x i k s a).mp hh),?_⟩
    simp [bondChain,hlo,siteChain]

def OnChain (c : ChainKey d) (v : Site d r) : Prop :=
  siteChain v=some c ∨ v=hub c.1 ∨ v=hub (c.1+unit c.2)

/-- A bond placed in a chain touches no spectator chain and no
coarse hub other than one of its two endpoints. -/
theorem bondChain_endpoints (U : Finset (Base d)) (e : ManySite.Bond (Region U r))
    (he : e∈internalBonds U r) {c : ChainKey d} (hc : bondChain U e=some c) :
    OnChain c e.lo.val ∧ OnChain c e.hi.val := by
  have hadj := (internalBonds_spec U e).mp he
  cases hlo : e.lo.val with
  | hub x =>
    cases hhi : e.hi.val with
    | hub y =>
      rw [hlo,hhi] at hadj
      exact False.elim hadj
    | node y i k s a =>
      have hkey : (y,i)=c := by simpa [bondChain,siteChain,hlo,hhi] using hc
      subst c
      rw [hlo,hhi] at hadj
      change hubPort x y i k s a at hadj
      refine ⟨Or.inr ?_,Or.inl rfl⟩
      cases s
      · exact Or.inl (congrArg hub hadj.2.2)
      · exact Or.inr (congrArg hub hadj.2.2)
  | node x i k s a =>
    have hkey : (x,i)=c := by simpa [bondChain,siteChain,hlo] using hc
    subst c
    cases hhi : e.hi.val with
    | hub y =>
      rw [hlo,hhi] at hadj
      change hubPort y x i k s a at hadj
      refine ⟨Or.inl rfl,Or.inr ?_⟩
      cases s
      · exact Or.inl (congrArg hub hadj.2.2)
      · exact Or.inr (congrArg hub hadj.2.2)
    | node y j l t b =>
      rw [hlo,hhi] at hadj
      change Adj (node x i k s a) (node y j l t b) at hadj
      exact ⟨Or.inl rfl,Or.inl (congrArg some (Prod.ext hadj.1.symm hadj.2.1.symm))⟩

/-- Factor the literal bond product of the induced region into
complete chains. This can be applied to the real classical weights,
with a separate boundary weight on the hubs. -/
theorem region_prod_by_chains {M : Type*} [CommMonoid M]
    (U : Finset (Base d)) (f : ManySite.Bond (Region U r) → M) :
    (∏ e ∈ internalBonds U r, f e) =
      ∏ c ∈ eligibleChains U,
        ∏ e ∈ (internalBonds U r).filter (fun e => bondChain U e=some c), f e := by
  classical
  have hm (e : ManySite.Bond (Region U r)) (he : e∈internalBonds U r) :
      bondChain U e ∈ (eligibleChains U).image some := by
    obtain ⟨c,hc,hr⟩ := bondChain_is_eligible U e he
    exact mem_image.mpr ⟨c,hc,hr.symm⟩
  rw [← prod_fiberwise_of_maps_to hm]
  exact prod_image (fun _ _ _ _ h => Option.some.inj h)

noncomputable def pointwiseChainWeight (U : Finset (Base d)) (r : ℕ)
    (x : Region U r → Spinor) (c : ChainKey d) : ℝ := by
  classical
  exact ∏ e ∈ (internalBonds U r).filter (fun e => bondChain U e=some c),
    (1+dot (staggeredDirection (regionSign U r) x e.lo)
      (staggeredDirection (regionSign U r) x e.hi))/2

theorem pointwiseChainWeight_local (U : Finset (Base d)) (r : ℕ)
    (c : ChainKey d) (x y : Region U r → Spinor)
    (h : ∀ v, OnChain c v.val → x v=y v) :
    pointwiseChainWeight U r x c=pointwiseChainWeight U r y c := by
  classical
  unfold pointwiseChainWeight
  apply prod_congr rfl
  intro e he
  obtain ⟨hb,hc⟩ := mem_filter.mp he
  obtain ⟨hL,hR⟩ := bondChain_endpoints U e hb hc
  unfold staggeredDirection
  rw [h e.lo hL,h e.hi hR]

/-- The actual finite quantum amplitude separates pointwise as
a boundary function times one factor for each complete coarse
chain. Each chain factor depends only on its own spins and the
two hub spins. Probability normalization and sphere integration
are separate from this geometric factorization. -/
theorem region_coherent_chain_product (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ D : (Region U r → Vec3) → ℝ, (∀ w, 0 ≤ D w) ∧
      (∀ x y, (∀ v, BoundaryHub U v → x v=y v) → D x=D y) ∧
      ∀ x : Region U r → Spinor, (∀ v, (x v).mass=1) →
        Complex.normSq (spinorEval x (tensorForm (2*(d+1)) ψ)) =
          D (fun v => (x v).bloch) * ∏ c ∈ eligibleChains U, pointwiseChainWeight U r x c := by
  obtain ⟨D,hD,hdep,hprod⟩ := region_coherent_boundary_weight U r ψ hψ hs hk
  refine ⟨D,hD,hdep,?_⟩
  intro x hx
  rw [hprod x hx,region_prod_by_chains]
  rfl

/-- The left and right hubs, plus one left/right copy of the
port-index set at every block along the chain. -/
abbrev ChainVertex (d r : ℕ) := Bool ⊕ (Layer r × Bool × PortIndex d)

noncomputable def chainVertex (c : ChainKey d) : ChainVertex d r → Site d r
  | Sum.inl b => if b then hub (c.1+unit c.2) else hub c.1
  | Sum.inr (k,s,a) => node c.1 c.2 k s a

theorem chain_ends_distinct (c : ChainKey d) : c.1+unit c.2≠c.1 := by
  intro h
  have he := congrFun h c.2
  simp [unit_apply] at he

theorem chainVertex_injective (c : ChainKey d) :
    Function.Injective (chainVertex (r:=r) c) := by
  rintro (a|⟨k,s,i⟩) (b|⟨l,t,j⟩) h
  · cases a <;> cases b <;> simp_all [chainVertex,chain_ends_distinct c,
      Ne.symm (chain_ends_distinct c)]
  · cases a <;> simp [chainVertex] at h
  · cases b <;> simp [chainVertex] at h
  · simpa [chainVertex] using h

theorem chainVertex_region (U : Finset (Base d)) (c : ChainKey d)
    (hc : c∈eligibleChains U) (v : ChainVertex d r) :
    chainVertex c v∈region U := by
  obtain ⟨hL,hR⟩ := (mem_eligibleChains U c).mp hc
  cases v with
  | inl b => cases b <;> simp [chainVertex,hL,hR]
  | inr u => obtain ⟨k,s,a⟩ := u; simp [chainVertex,hL,hR]

theorem onChain_iff_chainVertex (c : ChainKey d) (v : Site d r) :
    OnChain c v ↔ ∃ t : ChainVertex d r, chainVertex c t=v := by
  constructor
  · rintro (h|h|h)
    · cases v with
      | hub y => simp [siteChain] at h
      | node x i k s a =>
        have he : (x,i)=c := Option.some.inj h
        exact ⟨Sum.inr (k,s,a),congrArg (fun key : ChainKey d =>
          node key.1 key.2 k s a) he.symm⟩
    · exact ⟨Sum.inl false,h.symm⟩
    · exact ⟨Sum.inl true,h.symm⟩
  · rintro ⟨t,rfl⟩
    cases t with
    | inl b => cases b <;> simp [chainVertex,OnChain,siteChain]
    | inr u => obtain ⟨k,s,a⟩ := u; simp [chainVertex,OnChain,siteChain]

/-- The literal chain template: internal K_{z,z} edges with the
port pair removed, successive-port bridges, and one bond to each
hub. The orientation of the finite Hamiltonian is irrelevant here. -/
def chainTemplateAdj : ChainVertex d r → ChainVertex d r → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl b, Sum.inr (k,s,a) | Sum.inr (k,s,a), Sum.inl b =>
      a=0 ∧ ((b=false ∧ s=false ∧ k=first) ∨ (b=true ∧ s=true ∧ k=last))
  | Sum.inr (k,s,a), Sum.inr (l,t,b) =>
      match s,t with
      | false,true => portLink k l a b
      | true,false => portLink l k b a
      | _,_ => False

theorem chainVertex_adj_iff (c : ChainKey d) (u v : ChainVertex d r) :
    (lattice d r).Adj (chainVertex c u) (chainVertex c v) ↔ chainTemplateAdj u v := by
  have h := chain_ends_distinct c
  rcases u with (b|⟨k,s,a⟩) <;> rcases v with (q|⟨l,t,j⟩)
  · cases b <;> cases q <;> simp [chainVertex,chainTemplateAdj,lattice,Adj]
  · cases b <;> cases t <;> simp [chainVertex,chainTemplateAdj,lattice,Adj,hubPort,h,Ne.symm h]
  · cases q <;> cases s <;> simp [chainVertex,chainTemplateAdj,lattice,Adj,hubPort,h,Ne.symm h]
  · simp [chainVertex,chainTemplateAdj,lattice,Adj]; rfl

/-- Every edge in an eligible chain fibre is represented by an edge
of the literal template, including the retained hub endpoints. -/
theorem bondChain_has_template (U : Finset (Base d)) (e : ManySite.Bond (Region U r))
    (he : e∈internalBonds U r) {c : ChainKey d} (hc : bondChain U e=some c) :
    ∃ u v : ChainVertex d r,
      chainVertex c u=e.lo.val ∧ chainVertex c v=e.hi.val ∧ chainTemplateAdj u v := by
  obtain ⟨hL,hR⟩ := bondChain_endpoints U e he hc
  obtain ⟨u,hu⟩ := (onChain_iff_chainVertex c e.lo.val).mp hL
  obtain ⟨v,hv⟩ := (onChain_iff_chainVertex c e.hi.val).mp hR
  refine ⟨u,v,hu,hv,(chainVertex_adj_iff c u v).mp ?_⟩
  rw [hu,hv]
  exact (internalBonds_spec U e).mp he

#print axioms region_eq_hubs_union_chains
#print axioms bondChain_endpoints
#print axioms region_prod_by_chains
#print axioms pointwiseChainWeight_local
#print axioms region_coherent_chain_product
#print axioms chainVertex_adj_iff
#print axioms bondChain_has_template

end AKLT.CoarseRegion
