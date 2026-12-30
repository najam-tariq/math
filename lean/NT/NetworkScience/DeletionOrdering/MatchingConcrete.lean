import NT.NetworkScience.DeletionOrdering.MatchingModel
import NT.NetworkScience.DeletionOrdering.FiniteAbsence

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

def stubColor {n : ℕ} (p : Stub n) : Type3 := p.1

def baseline (plus : Bool) (n : ℕ) : Equiv.Perm (Stub n) :=
  ⟨stubPartner plus n,stubPartner plus n,stubPartner_involutive plus n,stubPartner_involutive plus n⟩

def poolColorPair {M : Counts} (i j : Type3) :
    {p : Pool M // p.1=i ∧ p.2.1=j} ≃ Fin (M i j) where
  toFun p := Fin.cast (congrArg₂ M p.2.1 p.2.2) p.1.2.2
  invFun x := ⟨⟨i,j,x⟩,rfl,rfl⟩
  left_inv p := by
    rcases p with ⟨⟨i',j',x⟩,hi,hj⟩
    change i'=i at hi
    change j'=j at hj
    subst i'
    subst j'
    rfl
  right_inv _ := rfl

lemma baseline_valid (plus : Bool) (n : ℕ) :
    Match.Valid (stubColor (n := n)) (poolCounts plus n) (baseline plus n) where
  involutive := stubPartner_involutive plus n
  noFixed := stubPartner_ne plus n
  counts i j := by
    have h₁ : (Match.incidence stubColor (baseline plus n) i j).card =
        (Finset.univ.filter (fun p : Pool (poolCounts plus n) => p.1=i ∧ p.2.1=j)).card := by
      unfold Match.incidence
      apply Match.count_equiv (toPool plus n)
      intro p
      simp [stubColor,baseline,toPool_preserves_type,stubPartner_type]
    have h₂ := Fintype.card_congr (poolColorPair (M := poolCounts plus n) i j)
    rw [h₁, ← Fintype.card_subtype]
    simpa only [Fintype.card_fin] using h₂

def exactFull (plus : Bool) (n : ℕ) : Match.Full (stubColor (n := n)) (poolCounts plus n) :=
  ⟨baseline plus n,baseline_valid plus n⟩

instance (plus : Bool) (n : ℕ) :
    Nonempty (Match.Full (stubColor (n := n)) (poolCounts plus n)) := ⟨exactFull plus n⟩

abbrev Vertex (n : ℕ) := Σ i : Type3, Fin (vertices n i)

def owner {n : ℕ} (p : Stub n) : Vertex n := ⟨p.1,p.2.1⟩

def owned {n : ℕ} (v : Vertex n) : Finset (Stub n) :=
  Finset.univ.filter (fun p => owner p=v)

def ownerFiberEquiv {n : ℕ} (v : Vertex n) :
    {p : Stub n // owner p=v} ≃ Fin (degree v.1) where
  toFun p := Fin.cast (congrArg (fun v : Vertex n => degree v.1) p.2) p.1.2.2
  invFun x := ⟨⟨v.1,(v.2,x)⟩,rfl⟩
  left_inv p := by
    obtain ⟨⟨i,k,x⟩,h⟩ := p
    change (⟨i,k⟩ : Vertex n)=v at h
    subst v
    rfl
  right_inv _ := rfl

lemma owned_card {n : ℕ} (v : Vertex n) : (owned v).card=degree v.1 := by
  rw [owned,← Fintype.card_subtype]
  exact (Fintype.card_congr (ownerFiberEquiv v)).trans (Fintype.card_fin _)

lemma degree_bound (i : Type3) : degree i≤5 := by
  fin_cases i <;> decide

def stubsOver {n : ℕ} (visited : Finset (Vertex n)) : Finset (Stub n) := visited.biUnion owned

theorem stubsOver_card {n : ℕ} (visited : Finset (Vertex n)) :
    (stubsOver visited).card ≤ 5*visited.card := by
  calc
    _ ≤ ∑ v∈visited, (owned v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v∈visited, 5 := Finset.sum_le_sum fun v _ => (owned_card v).le.trans (degree_bound v.1)
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl),mul_comm]

/-- The underlying simple graph of a stub matching: discard loops and
identify parallel edges, which leaves the vertex reachability relation
used for components. -/
def underlying {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M) :
    SimpleGraph (Vertex n) where
  Adj u v := u≠v ∧ ∃ a, owner a=u ∧ owner (p.1 a)=v
  symm := by
    rintro u v ⟨hne,a,ha,hb⟩
    refine ⟨hne.symm,p.1 a,hb,?_⟩
    rwa [p.2.involutive]
  loopless.irrefl := fun _ h => h.1 rfl

instance {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M) :
    DecidableRel (underlying p).Adj := fun _ _ => Classical.propDecidable _

theorem underlying_degree_le {n : ℕ} {M : Counts}
    (p : Match.Full (stubColor (n := n)) M) (v : Vertex n) :
    (underlying p).degree v ≤ degree v.1 := by
  have h : (underlying p).neighborFinset v ⊆ (owned v).image (fun a => owner (p.1 a)) := by
    intro w hw
    obtain ⟨_,a,ha,hb⟩ := ((underlying p).mem_neighborFinset v w).mp hw
    exact Finset.mem_image.mpr ⟨a,by simp [owned,ha],hb⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← owned_card v]
  exact (Finset.card_le_card h).trans Finset.card_image_le

theorem exact_ensemble_degree_le_five (plus : Bool) (n : ℕ)
    (p : Match.Full (stubColor (n := n)) (poolCounts plus n)) (v : Vertex n) :
    (underlying p).degree v ≤ 5 := (underlying_degree_le p v).trans (degree_bound v.1)

#print axioms baseline_valid
#print axioms exact_ensemble_degree_le_five

end Pairing
end
end Newman
