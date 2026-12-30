import Mathlib

open Finset

namespace W422

abbrev Room {k : ℕ} (q t : Fin k → ℕ) := Σ i : Fin k, Fin (q i) × Fin (t i)
abbrev Pattern {k : ℕ} (q : Fin k → ℕ) := (i : Fin k) → Fin (q i)
abbrev Vertex {k : ℕ} (q t : Fin k → ℕ) := Room q t ⊕ Pattern q

def relation {k : ℕ} {q t : Fin k → ℕ} : Vertex q t → Vertex q t → Prop
  | .inl v, .inl w => v.1 = w.1 ∧ v ≠ w
  | .inl v, .inr x => v.2.1 ≠ x v.1
  | .inr x, .inl v => v.2.1 ≠ x v.1
  | .inr _, .inr _ => False

instance {k : ℕ} (q t : Fin k → ℕ) : DecidableRel (@relation k q t) := by
  intro v w
  cases v <;> cases w <;> unfold relation <;> infer_instance

def patternGraph {k : ℕ} (q t : Fin k → ℕ) : SimpleGraph (Vertex q t) where
  Adj := relation
  symm := by
    intro a b ha
    cases a <;> cases b <;> simp only [relation] at *
    all_goals grind
  loopless := ⟨by intro a; cases a <;> simp [relation]⟩

instance {k : ℕ} (q t : Fin k → ℕ) : DecidableRel (patternGraph q t).Adj := inferInstanceAs (DecidableRel relation)

def Independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ G.Adj v w

def Dominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

/-- An independent dominating set of the pattern graph contains one vertex
per represented clique plus at least 2^(number of unrepresented cliques)
forced pattern vertices. In particular it has size at least k+1. -/
theorem patternGraph_idom_lower {k : ℕ} {q t : Fin k → ℕ} (hq : ∀ i, 2 ≤ q i)
    (S : Finset (Vertex q t)) (hind : Independent (patternGraph q t) S)
    (hdom : Dominating (patternGraph q t) S) : k+1 ≤ S.card := by
  classical
  let J : Finset (Fin k) :=
    univ.filter (fun i => ∃ p : Fin (q i) × Fin (t i), Sum.inl (⟨i,p⟩ : Room q t) ∈ S)
  have hj (i : J) : ∃ p : Fin (q i.val) × Fin (t i.val), Sum.inl (⟨i.val,p⟩ : Room q t) ∈ S :=
    (Finset.mem_filter.mp i.property).2
  let r (i : J) : Fin (q i.val) × Fin (t i.val) := Classical.choose (hj i)
  let leftRep (i : J) : Vertex q t := Sum.inl ⟨i.val, r i⟩
  have leftRep_mem (i : J) : leftRep i ∈ S := Classical.choose_spec (hj i)
  have leftRep_injective : Function.Injective leftRep := by
    intro i j h
    exact Subtype.ext (congrArg Sigma.fst (Sum.inl.inj h))

  let O := Jᶜ
  let tuple (b : O → Bool) : Pattern q := fun i =>
    if hi : i ∈ J then (r ⟨i,hi⟩).1
    else ⟨if b ⟨i, Finset.mem_compl.mpr hi⟩ then 1 else 0,
      by split <;> have h := hq i <;> omega⟩
  let rightRep (b : O → Bool) : Vertex q t := Sum.inr (tuple b)
  have rightRep_injective : Function.Injective rightRep := by
    intro b c h
    have ht : tuple b = tuple c := Sum.inr.inj h
    funext i
    have hi : i.val ∉ J := Finset.mem_compl.mp i.property
    have hv := congrArg Fin.val (congrFun ht i.val)
    simp [tuple, hi] at hv
    cases hb : b i <;> cases hc : c i <;> simp_all
  have rightRep_mem (b : O → Bool) : rightRep b ∈ S := by
    rcases hdom (rightRep b) with h | ⟨v, hv, ha⟩
    · exact h
    · exfalso
      cases v with
      | inr x => exact (show False from ha)
      | inl v =>
        rcases v with ⟨i,p⟩
        have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hv⟩
        have he : (Sum.inl (⟨i,p⟩ : Room q t) : Vertex q t) = leftRep ⟨i,hi⟩ := by
          by_contra hne
          apply hind _ hv _ (leftRep_mem ⟨i,hi⟩) hne
          exact ⟨rfl, fun hroom => hne (congrArg Sum.inl hroom)⟩
        have hp : p = r ⟨i,hi⟩ := by
          have hh := Sum.inl.inj he
          exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
        have hf : p.1 ≠ tuple b i := ha
        exact hf (by simp [tuple, hi, hp])

  let L : Finset (Vertex q t) := univ.image leftRep
  let R : Finset (Vertex q t) := univ.image rightRep
  have hL : L ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact leftRep_mem i
  have hR : R ⊆ S := by
    intro v hv
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    exact rightRep_mem b
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp hw
    change (Sum.inr (tuple b) : Vertex q t) = Sum.inl ⟨i.val, r i⟩ at e
    simp at e
  have cL : L.card = J.card := by simp [L, Finset.card_image_of_injective _ leftRep_injective]
  have cR : R.card = 2^(k-J.card) := by
    simp [R, O, Finset.card_image_of_injective _ rightRep_injective]
  have hc := Finset.card_le_card (Finset.union_subset hL hR)
  rw [Finset.card_union_of_disjoint hdis, cL, cR] at hc
  have hJ : J.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ J
  have hp : k-J.card < 2^(k-J.card) := Nat.lt_two_pow_self
  omega

#print axioms patternGraph_idom_lower

end W422
