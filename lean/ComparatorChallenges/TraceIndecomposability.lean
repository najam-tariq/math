/- Frozen reference for family 017. Keep separate from the candidate import graph. -/
import NT.GeometryAndTopology.TraceIndecomposability.Main

namespace FGTrace

variable {I R Charts K : Type*} [DecidableEq I] [CommRing R] [Field K]

/-- A rational function is identified by its meromorphic germ at a positive
chart point, and the rational-chart monomial Xᵉ there is the half-chart
monomial T²ᵉ. This is the usual function-field interpretation of a shear chart. -/
structure FunctionFieldAtlas (D : TraceModel I R Charts) (K : Type*) [Field K] where
  inclusion : K →+* R
  inclusion_injective : Function.Injective inclusion
  coordinate : Charts → Laurent I →+* K
  compatible : ∀ C q, inclusion (coordinate C q) = (D.chart C).embed (doubleLaurent q)

def PositiveRational {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K) (f : K) : Prop :=
  ∀ C : Charts, ∃ q : Laurent I, Positive q ∧ F.coordinate C q = f

theorem rationalize {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K)
    {f : R} (h : PositiveInAtlas D f) :
    ∃ g : K, F.inclusion g = f ∧ PositiveRational F g := by
  obtain ⟨q,_,hq⟩ := h D.chosenChart
  let g := F.coordinate D.chosenChart q
  have hg : F.inclusion g = f := (F.compatible D.chosenChart q).trans hq
  refine ⟨g,hg,fun C => ?_⟩
  obtain ⟨p,hp,he⟩ := h C
  exact ⟨p,hp,F.inclusion_injective ((F.compatible C p).trans (he.trans hg.symm))⟩

def RationallySplits {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K) (p : K) : Prop :=
  ∃ f g : K, f ≠ 0 ∧ g ≠ 0 ∧ PositiveRational F f ∧ PositiveRational F g ∧ p = f+g

theorem rational_counterexample {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K) :
    ∃ p : K, F.inclusion p = tracePower D.ρ witnessLoop 2 ∧ RationallySplits F p := by
  obtain ⟨f,g,hf,hg,hfpos,hgpos,h⟩ := (rank_two_square_decomposition D).2.2
  obtain ⟨f',ef,pf⟩ := rationalize F hfpos
  obtain ⟨g',eg,pg⟩ := rationalize F hgpos
  refine ⟨f'+g',?_,f',g',?_,?_,pf,pg,rfl⟩
  · rw [map_add,ef,eg]
    exact h.symm
  · intro he
    exact hf (by rw [← ef,he,map_zero])
  · intro he
    exact hg (by rw [← eg,he,map_zero])

/-- The printed atomicity condition with normalized traces represented in
the rational function field. Even the nonperipheral rank-two restriction
fails, so the unrestricted claim fails as well. -/
def Conjecture9_1 {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K) : Prop :=
  ∀ (w : SurfaceGroup) (n : ℕ) (p : K), w ≠ 1 → ¬ Peripheral w →
    0<n → F.inclusion p = tracePower D.ρ w n → ¬ RationallySplits F p

theorem not_conjecture9_1 {D : TraceModel I R Charts} (F : FunctionFieldAtlas D K) :
    ¬ Conjecture9_1 F := by
  intro h
  obtain ⟨p,hp,hs⟩ := rational_counterexample F
  exact h witnessLoop 2 p nonperipheral_witness.1 nonperipheral_witness.2 (by decide) hp hs

#print axioms rational_counterexample
#print axioms not_conjecture9_1

end FGTrace
