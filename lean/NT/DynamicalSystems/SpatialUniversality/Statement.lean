import NT.DynamicalSystems.SpatialUniversality.MultiplicativeConjugacy
import NT.DynamicalSystems.SpatialUniversality.RegularConjugacy
import NT.DynamicalSystems.SpatialUniversality.FirstHit

namespace FeigenbaumSpatial

open Filter Set Function
open scoped Topology

/-- The exact pieces of the archived quadratic core used by the
obstruction. These are mathematical hypotheses on the model; no
assertion about the published superstable parameter sequence is used. -/
structure ArchivedCore (a : ℝ) (F : ℝ → ℝ) : Prop where
  a_pos : 0<a
  a_upper : a≤1/4
  tip : ∀ x∈Icc (-a) a, F x=1-x^2/a
  tile : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x
  invariant : MapsTo F (core a) (core a)
  continuous_right : ContinuousOn F (Icc 0 1)
  differentiable_right : ∀ x∈Ioo (0:ℝ) 1, DifferentiableAt ℝ F x

def pointAtDepth (a q : ℝ) (n : ℕ) : ℝ := ((-a)^n)*q

/-- Complete statement of the checked obstruction for this route.
It deliberately does not state the negation of spatial universality. -/
structure CoreObstruction (a q : ℝ) (F : ℝ → ℝ) : Prop where
  original_stationary_preimage : F q=0 ∧ HasDerivAt F 0 q
  loss_of_order_two : Tendsto (fun x => (F (F q)-F (F x))/(x-q)^2) (𝓝[≠] q) (𝓝 0)
  depth_points_converge : Tendsto (pointAtDepth a q) atTop (𝓝 0)
  first_hits_are_flat : ∀ n : ℕ, (F^[2^n]) (pointAtDepth a q n)=0 ∧
    HasDerivAt (F^[2^n]) 0 (pointAtDepth a q n) ∧
    ∀ j<2^n, (F^[j]) (pointAtDepth a q n)≠0
  no_regular_coordinate_repair : ∀ {G H : ℝ → ℝ} {D : ℝ},
    IntertwinesOn (core a) F G H → ContDiffAt ℝ 1 H 0 → HasDerivAt H D 0 → 0<D →
    ∀ᶠ n : ℕ in atTop, ¬ ∀ j<2^n, ∃ e : ℝ, e≠0 ∧
      HasDerivAt G e ((G^[j]) (H (pointAtDepth a q n)))
  no_family_repair : ∀ {u D g : ℝ} {G H τ : ℝ → ℝ},
    u<0 → 0<D → StrictMono H → HasDerivAt H D 0 →
    FamilyIntertwines (core a) u F G H τ → HasDerivAt G g (H q) → g=0

/-- Applies to both archived spatial parameters (249/1000 and 1/4).
The right preimage is constructed by the intermediate value theorem;
both no-go statements use the same fixed point. -/
theorem archived_quadratic_core_obstruction {a : ℝ} {F : ℝ → ℝ}
    (h : ArchivedCore a F) :
    ∃ q∈Ioo (0:ℝ) 1, transition a q=q ∧ CoreObstruction a q F := by
  obtain ⟨q,hq,hfix⟩ := transition_has_fixed_point h.a_pos
  obtain ⟨hl,hr⟩ := fixed_mem h.a_pos h.a_upper hq hfix
  have hq' : q∈Ioo (0:ℝ) 1 := ⟨by linarith only [hl,h.a_upper],hr⟩
  have hd := h.differentiable_right q hq'
  obtain ⟨hz,hder⟩ := fixed_inverse_stationary h.a_pos h.a_upper hq hfix h.tile hd
  obtain ⟨ht,hflat⟩ := quadratic_core_flat_return_tower h.a_pos h.a_upper hq hfix h.tip
    h.tile h.invariant hd
  refine ⟨q,hq',hfix,⟨⟨hz,hder⟩,second_return_loses_quadratic_tip h.a_pos hz hder h.tip,
    ht,?_,?_,?_⟩⟩
  · intro n
    obtain ⟨hi,hv,hd⟩ := hflat n
    exact ⟨hv,hd,quadratic_core_first_hit h.a_pos h.a_upper h.tip h.tile h.invariant n hv⟩
  · intro G H D hI hC hH₀ hD
    exact quadratic_core_eventually_no_regular_repair h.a_pos h.a_upper hq hfix
      h.tip h.tile h.invariant hd hI hC hH₀ hD
  · intro u D g G H τ hu hD hmono hH₀ hf hG
    have hc : ContinuousOn F (Icc 0 q) :=
      h.continuous_right.mono (fun x hx => ⟨hx.1,hx.2.trans hq.2⟩)
    exact quadratic_core_no_multiplicative_repair h.a_pos h.a_upper hu hD hq hfix h.tile
      h.tip hc hd hmono hH₀ hf hG

#print axioms archived_quadratic_core_obstruction

end FeigenbaumSpatial
