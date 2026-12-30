import NT.NetworkScience.DeletionOrdering.SimpleGraphMatchings
import NT.NetworkScience.DeletionOrdering.WeightedMatchingLaw

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace OneType

open Match

variable {A V I : Type*} [Fintype A] [Fintype V]

def matchingGraph (owner : A→V) (p : Bare A) : SimpleGraph V :=
  graph owner (bareEquiv p)

def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e∈G.edgeSet)

@[simp] lemma mem_graphEdges (G : SimpleGraph V) (e : Sym2 V) :
    e∈graphEdges G ↔ e∈G.edgeSet := by simp [graphEdges]

def edgeFor (owner : A→V) (p : Bare A) (a : A) : Sym2 V :=
  s(owner a, owner (p.1 a))

lemma edgeFor_mem (owner : A→V) (p : Bare A) (hp : IsSimpleMatching owner p) (a : A) :
    edgeFor owner p a∈graphEdges (matchingGraph owner p) := by
  apply (mem_graphEdges _ _).mpr
  exact ⟨(hp.loopless a).symm,a,rfl,rfl⟩

lemma edgeFor_mate (owner : A→V) (p : Bare A) (a : A) :
    edgeFor owner p (p.1 a)=edgeFor owner p a := by
  unfold edgeFor
  rw [p.2.involutive a]
  exact Sym2.eq_swap

lemma edgeFor_injOn (owner : A→V) (p : Bare A) (hp : IsSimpleMatching owner p) :
    Set.InjOn (edgeFor owner p) (Finset.univ.filter (anchor p) : Set A) := by
  intro a ha b hb h
  have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hp.noParallel a b h₁ h₂
  · have hh : a=p.1 b :=
      hp.noParallel a (p.1 b) h₁ (h₂.trans (congrArg owner (p.2.involutive b)).symm)
    exact (((anchor_pair p b).mp (hh ▸ ha')) hb').elim

lemma edges_image_anchor (owner : A→V) (p : Bare A) (hp : IsSimpleMatching owner p) :
    (Finset.univ.filter (anchor p)).image (edgeFor owner p)=graphEdges (matchingGraph owner p) := by
  ext e
  constructor
  · intro he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact edgeFor_mem owner p hp a
  · refine Sym2.ind ?_ e
    intro u v he
    have hAdj : (matchingGraph owner p).Adj u v := (mem_graphEdges _ _).mp he
    obtain ⟨_,a,ha,hb⟩ := hAdj
    have hh : edgeFor owner p a=s(u,v) := by
      change s(owner a,owner (p.1 a))=s(u,v)
      rw [ha, show owner (p.1 a)=v from hb]
    by_cases h : anchor p a
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hh⟩
    · exact Finset.mem_image.mpr ⟨p.1 a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(anchor_pair p a).mpr h⟩,(edgeFor_mate owner p a).trans hh⟩

/-- Eq. (29) on simple graphs: one factor for each unordered edge. -/
def directGraphWeight (color : V→I) (E : I→I→ℝ) (hE : ∀ i j,E i j=E j i)
    (G : SimpleGraph V) : ℝ :=
  ∏ e ∈ graphEdges G, Sym2.lift ⟨fun u v => E (color u) (color v),fun _ _ => hE _ _⟩ e

theorem simple_edgeWeight_eq (owner : A→V) (color : V→I) (E : I→I→ℝ)
    (hE : ∀ i j,E i j=E j i) (p : Bare A) (hp : IsSimpleMatching owner p) :
    edgeWeight (color ∘ owner) E p=directGraphWeight color E hE (matchingGraph owner p) := by
  unfold directGraphWeight
  rw [← edges_image_anchor owner p hp, Finset.prod_image (edgeFor_injOn owner p hp)]
  rfl

def DegreeGraphs (owner : A→V) :=
  {G : SimpleGraph V // ∀ v,Fintype.card (OwnerFiber owner v)=G.degree v}

instance (owner : A→V) : Fintype (DegreeGraphs owner) := by
  unfold DegreeGraphs
  exact Fintype.ofFinite _

lemma simpleRep_degree (owner : A→V) (G : SimpleGraph V) (p : SimpleRep owner G) :
    ∀ v,Fintype.card (OwnerFiber owner v)=G.degree v := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (p.labels v)

def simpleToDegreeGraph (owner : A→V) (p : {p : Bare A // IsSimpleMatching owner p}) :
    DegreeGraphs owner :=
  ⟨matchingGraph owner p.1,simpleRep_degree owner _ ⟨p.1,p.2,rfl⟩⟩

def degreeGraphRepEquiv (owner : A→V) :
    {p : Bare A // IsSimpleMatching owner p} ≃ Σ G : DegreeGraphs owner, SimpleRep owner G.1 where
  toFun p := ⟨simpleToDegreeGraph owner p, ⟨p.1,p.2,rfl⟩⟩
  invFun x := ⟨x.2.1,x.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨G,hG⟩,p,hp,he⟩
    change graph owner (bareEquiv p)=G at he
    subst G
    rfl

def labelingFactor (owner : A→V) : ℕ :=
  ∏ v, (Fintype.card (OwnerFiber owner v)).factorial

lemma degreeGraphRep_card (owner : A→V) (G : DegreeGraphs owner) :
    Fintype.card (SimpleRep owner G.1)=labelingFactor owner := by
  rw [simple_rep_count owner G.1 G.2]
  unfold labelingFactor
  simp_rw [G.2]

/-- Group simple matchings by their actual graph. The common
multiplicity is the product of prescribed degree factorials. -/
theorem simple_graph_weight_sum (owner : A→V) (color : V→I) (E : I→I→ℝ)
    (hE : ∀ i j,E i j=E j i) (f : SimpleGraph V→ℝ) :
    (∑ p ∈ Finset.univ.filter (IsSimpleMatching owner),
      edgeWeight (color ∘ owner) E p*f (matchingGraph owner p)) =
    (labelingFactor owner:ℝ)*(∑ G : DegreeGraphs owner,directGraphWeight color E hE G.1*f G.1) := by
  let g (x : Σ G : DegreeGraphs owner, SimpleRep owner G.1) :=
    edgeWeight (color ∘ owner) E x.2.1*f x.1.1
  have hg (x : Σ G : DegreeGraphs owner, SimpleRep owner G.1) :
      g x=directGraphWeight color E hE x.1.1*f x.1.1 := by
    unfold g
    rw [simple_edgeWeight_eq owner color E hE x.2.1 x.2.2.1]
    exact congrArg (fun G => directGraphWeight color E hE G*f x.1.1) x.2.2.2
  calc
    _ = ∑ p : {p : Bare A // IsSimpleMatching owner p}, g (degreeGraphRepEquiv owner p) := by
      exact Finset.sum_subtype _ (fun _ => by simp) _
    _ = ∑ x, g x := (degreeGraphRepEquiv owner).sum_comp g
    _ = _ := by
      simp_rw [hg]
      rw [Fintype.sum_sigma,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro G _
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,degreeGraphRep_card,Sigma.fst]

#print axioms simple_edgeWeight_eq
#print axioms simple_graph_weight_sum

end OneType
end
end Newman
