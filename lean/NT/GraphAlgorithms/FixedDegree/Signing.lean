import NT.GraphAlgorithms.FixedDegree.TwoLift
import NT.GraphAlgorithms.FixedDegree.Spectral

open Finset Matrix
open scoped Matrix BigOperators

namespace FixedDegree

variable {V E : Type*}

def Network.baseGraph (G : Network V E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range G.edgePair)

theorem Network.baseEdge_mem (G : Network V E) (h : G.BaseSimple) (e : E) :
    G.edgePair e ∈ G.baseGraph.edgeSet := by
  rw [Network.baseGraph,SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨e,rfl⟩,fun hd => h.1 e (Sym2.mk_isDiag_iff.mp hd)⟩

def Network.baseEdge (G : Network V E) (h : G.BaseSimple) (e : E) :
    G.baseGraph.edgeSet := ⟨G.edgePair e,G.baseEdge_mem h e⟩

theorem Network.baseEdge_surj (G : Network V E) (h : G.BaseSimple) :
    Function.Surjective (G.baseEdge h) := by
  rintro ⟨e,he⟩
  rw [Network.baseGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
  obtain ⟨f,hf⟩ := he.1
  exact ⟨f,Subtype.ext hf⟩

/-- The ordinary signed adjacency matrix: edge entries are ±1, other
entries are zero. It uses only the unsigned graph and its edge signs. -/
noncomputable def signedAdj (G : SimpleGraph V) (sig : G.edgeSet → Bool) : Matrix V V ℝ := by
  classical
  exact fun a b => if h : G.Adj a b then edgeSign (sig ⟨s(a,b),h⟩) else 0

theorem signedAdj_symm (G : SimpleGraph V) (sig : G.edgeSet → Bool) :
    (signedAdj G sig).IsHermitian := by
  classical
  ext a b
  change star (signedAdj G sig b a) = signedAdj G sig a b
  rw [star_trivial]
  by_cases h : G.Adj a b
  · simp only [signedAdj, dif_pos h, dif_pos (G.symm h)]
    have he : (⟨s(a,b),h⟩ : G.edgeSet) = ⟨s(b,a),G.symm h⟩ := Subtype.ext Sym2.eq_swap
    rw [he]
  · have hn : ¬ G.Adj b a := fun hb => h (G.symm hb)
    simp [signedAdj,h,hn]

variable [Fintype V] [Fintype E]

noncomputable def Network.signMatrix (G : Network V E) (sg : E → Bool) : Matrix V V ℝ := by
  classical
  exact ∑ e, (Matrix.single (G.tail e) (G.head e) (edgeSign (sg e)) +
    Matrix.single (G.head e) (G.tail e) (edgeSign (sg e)))

omit [Fintype V] in
theorem Network.signMatrix_eq (G : Network V E) (hs : G.BaseSimple)
    (sg : G.baseGraph.edgeSet → Bool) :
    G.signMatrix (sg ∘ G.baseEdge hs) = signedAdj G.baseGraph sg := by
  classical
  ext a b
  unfold Network.signMatrix
  rw [Matrix.sum_apply]
  change (∑ e, _ ) = _
  have ho (e : E) :
      ((Matrix.single (G.tail e) (G.head e) (edgeSign (sg (G.baseEdge hs e))) +
          Matrix.single (G.head e) (G.tail e) (edgeSign (sg (G.baseEdge hs e)))) : Matrix V V ℝ) a b =
        if G.edgePair e = s(a,b) then edgeSign (sg (G.baseEdge hs e)) else 0 := by
    simp only [Matrix.add_apply,Matrix.single_apply]
    by_cases h₁ : G.tail e = a ∧ G.head e = b
    · have h₂ : ¬ (G.head e = a ∧ G.tail e = b) :=
        fun h => hs.1 e (h₁.1.trans h.1.symm)
      have hp : G.edgePair e = s(a,b) := Sym2.eq_iff.mpr (Or.inl h₁)
      rw [if_pos h₁,if_neg h₂,if_pos hp,add_zero]
    · by_cases h₂ : G.head e = a ∧ G.tail e = b
      · have hp : G.edgePair e = s(a,b) := Sym2.eq_iff.mpr (Or.inr ⟨h₂.2,h₂.1⟩)
        rw [if_neg h₁,if_pos h₂,if_pos hp,zero_add]
      · have hp : G.edgePair e ≠ s(a,b) := by
          intro h
          rcases Sym2.eq_iff.mp h with h | h
          · exact h₁ h
          · exact h₂ ⟨h.2,h.1⟩
        rw [if_neg h₁,if_neg h₂,if_neg hp,zero_add]
  have hr : (∑ e, ((Matrix.single (G.tail e) (G.head e) (edgeSign (sg (G.baseEdge hs e))) +
          Matrix.single (G.head e) (G.tail e) (edgeSign (sg (G.baseEdge hs e)))) : Matrix V V ℝ) a b) =
        ∑ e, if G.edgePair e = s(a,b) then edgeSign (sg (G.baseEdge hs e)) else 0 :=
    sum_congr rfl (fun e _ => ho e)
  change (∑ e, ((Matrix.single (G.tail e) (G.head e) (edgeSign (sg (G.baseEdge hs e))) +
          Matrix.single (G.head e) (G.tail e) (edgeSign (sg (G.baseEdge hs e)))) : Matrix V V ℝ) a b) = _
  rw [hr]
  by_cases h : G.baseGraph.Adj a b
  · obtain ⟨e,he⟩ := G.baseEdge_surj hs ⟨s(a,b),h⟩
    have hp : G.edgePair e = s(a,b) := congrArg Subtype.val he
    rw [signedAdj,dif_pos h,Finset.sum_eq_single e]
    · rw [if_pos hp,he]
    · intro f _ hne
      apply if_neg
      intro hf
      exact hne (hs.2 (hf.trans hp.symm))
    · simp
  · rw [signedAdj,dif_neg h]
    apply sum_eq_zero
    intro e _
    apply if_neg
    intro he
    apply h
    change s(a,b) ∈ G.baseGraph.edgeSet
    exact he ▸ G.baseEdge_mem hs e

theorem Network.signMatrix_form (G : Network V E) (sg : E → Bool) (g : V → ℝ) :
    g ⬝ᵥ (G.signMatrix sg *ᵥ g) = G.signedForm sg g := by
  classical
  unfold Network.signMatrix Network.signedForm
  rw [Matrix.sum_mulVec,dotProduct_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Matrix.add_mulVec,dotProduct_add,Matrix.single_mulVec,Matrix.single_mulVec]
  change g ⬝ᵥ Pi.single (G.tail e) (edgeSign (sg e) * g (G.head e)) +
    g ⬝ᵥ Pi.single (G.head e) (edgeSign (sg e) * g (G.tail e)) = _
  rw [dotProduct_single,dotProduct_single]
  ring

theorem Network.signMatrix_const [DecidableEq V] (G : Network V E) (v : V) :
    (G.signMatrix (fun _ => false) *ᵥ fun _ => 1) v =
      ∑ e, ((if v = G.tail e then (1:ℝ) else 0) + (if v = G.head e then 1 else 0)) := by
  classical
  unfold Network.signMatrix
  rw [Matrix.sum_mulVec,Finset.sum_apply]
  apply sum_congr rfl
  intro e _
  simp [Matrix.add_mulVec,Matrix.single_mulVec,edgeSign,Function.update_apply]

omit [Fintype V] in
theorem signedAdj_unsigned (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedAdj G (fun _ => false) = G.adjMatrix ℝ := by
  classical
  ext a b
  by_cases h : G.Adj a b <;> simp [signedAdj,SimpleGraph.adjMatrix_apply,edgeSign,h]

theorem Network.baseGraph_degree (G : Network V E) (hs : G.BaseSimple) (hc : G.Cubic)
    [DecidableRel G.baseGraph.Adj] (v : V) : G.baseGraph.degree v = 3 := by
  classical
  have h := G.signMatrix_const v
  rw [show (fun _ : E => false) = (fun _ : G.baseGraph.edgeSet => false) ∘ G.baseEdge hs from rfl,
    G.signMatrix_eq hs, signedAdj_unsigned] at h
  have hw := hc (Pi.single v (1 : ℝ))
  have hi : (∑ w, (Pi.single v (1 : ℝ)) w) = 1 := by simp
  rw [hi,mul_one] at hw
  simp only [Pi.single_apply] at hw
  have hw' : (∑ e, ((if v = G.tail e then (1:ℝ) else 0) +
      (if v = G.head e then 1 else 0))) = 3 := by simpa only [eq_comm] using hw
  rw [hw'] at h
  have hsum : (G.baseGraph.adjMatrix ℝ *ᵥ fun _ => 1) v = (G.baseGraph.degree v : ℝ) := by
    simpa only [Function.const_apply,mul_one] using
      (SimpleGraph.adjMatrix_mulVec_const_apply (G := G.baseGraph) (a := (1:ℝ)) (v := v))
  rw [hsum] at h
  exact_mod_cast h

theorem Network.baseGraph_connected (G : Network V E) [Nonempty V]
    (hs : G.BaseSimple) (hg : G.BaseGap) : G.baseGraph.Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G.baseGraph)).mpr
  let u : V := Classical.choice (inferInstance : Nonempty V)
  refine ⟨u,fun v => ?_⟩
  by_contra huv
  let f (i : V) : ℝ := if G.baseGraph.Reachable u i then 0 else 1
  let c := (∑ i, f i)/(Fintype.card V : ℝ)
  let g (i : V) := f i - c
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have hz : ∑ i, g i = 0 := by
    unfold g
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    dsimp [c]
    field_simp
    ring
  have he : G.baseEnergy g = 0 := by
    unfold Network.baseEnergy
    apply sum_eq_zero
    intro e _
    have ha : G.baseGraph.Adj (G.tail e) (G.head e) := G.baseEdge_mem hs e
    have hr := ha.reachable
    have hh : G.baseGraph.Reachable u (G.tail e) ↔ G.baseGraph.Reachable u (G.head e) :=
      ⟨fun h => h.trans hr,fun h => h.trans hr.symm⟩
    simp [g,f,hh]
  have hne : g u ≠ g v := by
    simp [g,f,huv]
    intro h
    linarith
  have hn' : 0 < ∑ i, g i^2 := by
    apply sum_pos' (fun _ _ => sq_nonneg _)
    by_cases hu : g u = 0
    · exact ⟨v,mem_univ _,sq_pos_of_ne_zero (fun h => hne (hu.trans h.symm))⟩
    · exact ⟨u,mem_univ _,sq_pos_of_ne_zero hu⟩
  have hb := hg g hz
  rw [he] at hb
  linarith

/-- The degree-three case of Marcus–Spielman–Srivastava, Interlacing
Families I, Theorem 5.3. This input concerns one signing of one finite
simple graph and bounds the eigenvalues of its actual signed matrix.
It makes no assertion about two-lifts or an unbounded family. -/
def CubicGoodSigning : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    ∃ sig : G.edgeSet → Bool,
      ∀ (t : ℝ) (f : V → ℝ), f ≠ 0 → signedAdj G sig *ᵥ f = t • f → t ≤ ramanujanUpper

theorem Network.good_base_signing {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (hs : G.BaseSimple) (hc : G.Cubic) (hr : G.OneSided) (mss : CubicGoodSigning) :
    ∃ sg : E → Bool, ∀ f : V → ℝ, G.signedForm sg f ≤ ramanujanUpper * sqNorm f := by
  classical
  obtain ⟨s, h⟩ := mss V G.baseGraph
    (G.baseGraph_connected hs (G.baseGap_of_adjacency hc hr)) (G.baseGraph_degree hs hc)
  refine ⟨s ∘ G.baseEdge hs, fun f => ?_⟩
  rw [← G.signMatrix_form, G.signMatrix_eq hs]
  exact real_spectral_upper _ (signedAdj_symm _ _) _ h f

#print axioms Network.good_base_signing

end FixedDegree
