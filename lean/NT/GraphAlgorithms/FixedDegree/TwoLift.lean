import NT.GraphAlgorithms.FixedDegree.BaseGap

open Finset
open scoped BigOperators

namespace FixedDegree

variable {V E : Type*}

def Network.edgePair (G : Network V E) (e : E) : Sym2 V := s(G.tail e,G.head e)

def Network.BaseSimple (G : Network V E) : Prop :=
  (∀ e, G.tail e ≠ G.head e) ∧ Function.Injective G.edgePair

def Network.BaseBipartite (G : Network V E) : Prop :=
  ∃ col : V → Bool, ∀ e, col (G.tail e) ≠ col (G.head e)

def switch (neg : Bool) (b : Bool) : Bool := if neg then !b else b

def edgeSign (neg : Bool) : ℝ := if neg then -1 else 1

/-- Each edge has two lifts. Negative edges exchange the two sheets. -/
def Network.twoLift (G : Network V E) (s : E → Bool) : Network (V × Bool) (E × Bool) where
  tail e := (G.tail e.1,e.2)
  head e := (G.head e.1,switch (s e.1) e.2)

theorem Network.twoLift_simple (G : Network V E) (s : E → Bool) (hs : G.BaseSimple) :
    (G.twoLift s).BaseSimple := by
  constructor
  · intro e h
    exact hs.1 e.1 (congrArg Prod.fst h)
  · intro a b h
    obtain ⟨e,i⟩ := a
    obtain ⟨f,j⟩ := b
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have he : e=f := hs.2 (Sym2.eq_iff.mpr (Or.inl ⟨congrArg Prod.fst h₁,congrArg Prod.fst h₂⟩))
      exact Prod.ext he (show i=j from congrArg (fun q : V × Bool => q.2) h₁)
    · have he : e=f := hs.2 (Sym2.eq_iff.mpr (Or.inr ⟨congrArg Prod.fst h₁,congrArg Prod.fst h₂⟩))
      subst f
      exact (hs.1 e (congrArg Prod.fst h₁)).elim

theorem Network.twoLift_bipartite (G : Network V E) (s : E → Bool) (h : G.BaseBipartite) :
    (G.twoLift s).BaseBipartite := by
  obtain ⟨col,hcol⟩ := h
  exact ⟨fun v => col v.1,fun e => hcol e.1⟩

variable [Fintype V] [Fintype E]

theorem Network.twoLift_cubic (G : Network V E) (s : E → Bool) (hc : G.Cubic) :
    (G.twoLift s).Cubic := by
  intro g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  let f (v : V) := g (v,false) + g (v,true)
  have h₀ (v : V) : (∑ b : Bool, g (v,b)) = f v := by simp [f,add_comm]
  simp_rw [h₀]
  rw [← hc f]
  apply sum_congr rfl
  intro e _
  cases hs : s e <;> simp [Network.twoLift,switch,f,hs] <;> ring

noncomputable def liftEven (f : V × Bool → ℝ) (v : V) : ℝ := (f (v,false)+f (v,true))/2
noncomputable def liftOdd (f : V × Bool → ℝ) (v : V) : ℝ := (f (v,false)-f (v,true))/2

theorem lift_sum (f : V × Bool → ℝ) : ∑ x, f x = 2 * ∑ x, liftEven f x := by
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro v _
  simp [liftEven]
  ring

theorem lift_norm (f : V × Bool → ℝ) :
    sqNorm f = 2 * (sqNorm (liftEven f) + sqNorm (liftOdd f)) := by
  unfold sqNorm
  rw [Fintype.sum_prod_type,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro v _
  simp [liftEven,liftOdd]
  ring

noncomputable def Network.signedForm (G : Network V E) (s : E → Bool) (f : V → ℝ) : ℝ :=
  2 * ∑ e, edgeSign (s e) * f (G.head e) * f (G.tail e)

omit [Fintype V] in
theorem Network.twoLift_form (G : Network V E) (s : E → Bool) (f : V × Bool → ℝ) :
    (G.twoLift s).adjacencyForm f =
      2 * (G.adjacencyForm (liftEven f) + G.signedForm s (liftOdd f)) := by
  unfold Network.adjacencyForm Network.signedForm
  rw [Fintype.sum_prod_type,← mul_add,← sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  cases hs : s e <;>
    simp [Network.twoLift,edgeSign,switch,hs,liftEven,liftOdd] <;> ring

noncomputable def ramanujanUpper : ℝ := 2 * Real.sqrt 2

def Network.OneSided (G : Network V E) : Prop :=
  ∀ f : V → ℝ, (∑ v, f v) = 0 → G.adjacencyForm f ≤ ramanujanUpper * sqNorm f

theorem Network.twoLift_bound (G : Network V E) (s : E → Bool)
    (h : G.OneSided) (hs : ∀ f : V → ℝ, G.signedForm s f ≤ ramanujanUpper * sqNorm f) :
    (G.twoLift s).OneSided := by
  intro f hf
  have hh : (∑ v, liftEven f v) = 0 := by
    have he := lift_sum f
    rw [hf] at he
    linarith
  rw [G.twoLift_form, lift_norm]
  linarith only [h (liftEven f) hh, hs (liftOdd f)]

#print axioms Network.twoLift_bound

end FixedDegree
