import Witness.AttractingBoundary
import Witness.CenterStability

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

/-- Possible limits when the attracting doubled cycle is followed
backwards from the next critical center, stopping no later than p. -/
def DaughterBoundary (f : ℝ→ℝ) (k : ℕ) (p a x : ℝ) : Prop :=
  (minimalPeriod (fun z => a*f z) x=k*2 ∧ |cycleSlope f (k*2) (a,x)|≤1 ∧
    (a=p ∨ |cycleSlope f (k*2) (a,x)|=1)) ∨
  (minimalPeriod (fun z => a*f z) x=k ∧ cycleSlope f k (a,x)= -1 ∧
    cycleSlope f (k*2) (a,x)=1)

/-- A maximal *attracting* continuation from b. This is not an assertion
that its lower endpoint equals a particular flip of the old branch. -/
structure DaughterArc (f : ℝ→ℝ) (k : ℕ) (c p b a : ℝ) (X : ℝ→ℝ) : Prop where
  bounds : a∈Ico p b
  arc : StableArc f (k*2) c b (Ioc a b) X
  maximal : ∀ l∈Reaches f (k*2) c b p, a≤l
  inside : ∀ t∈Ioc a b, X t∈Ioo (0:ℝ) 1
  avoids : ∀ t∈Ioo a b, ∀ j : ℕ, ((fun z => t*f z)^[j]) (X t)≠c
  cluster : ∃ x∈Icc (0:ℝ) 1, ∃ q : ℕ→ℝ, StrictAnti q ∧
    (∀ j, q j∈Ioo a b) ∧ Tendsto q atTop (𝓝 a) ∧ Tendsto (X ∘ q) atTop (𝓝 x)
  limits : ∀ (q : ℕ→ℝ) (x : ℝ), (∀ j, q j∈Ioc a b) → Tendsto q atTop (𝓝 a) →
    Tendsto (X ∘ q) atTop (𝓝 x) → DaughterBoundary f k p a x

theorem daughter_from_center {f : ℝ→ℝ} {c d p b : ℝ} {n : ℕ}
    (h : AppendixAShape f c d) (hp : p<b)
    (hfirst : firstNewAfter (fun t x => t*f x) c (2^(n+1)) p b)
    (hper : minimalPeriod (fun z => b*f z) c=2^(n+1)) :
    ∃ a X, DaughterArc f (2^n) c p b a X := by
  have hc : IsPeriodicPt (fun z => b*f z) (2^(n+1)) c := by
    rw [←hper]; exact isPeriodicPt_minimalPeriod _ _
  have hm : 0 < (2:ℕ)^(n+1) := by positivity
  have hs : StableMark f (2^(n+1)) b c := by
    refine ⟨hper,?_⟩
    unfold cycleSlope
    change |deriv ((fun z => b*f z)^[2^(n+1)]) c|<1
    rw [(h.superstable_center hm hc).1.deriv,abs_zero]
    exact zero_lt_one
  obtain ⟨a,ha,X,hX,hmin⟩ := maximal_stable_arc h.smooth hm hp hs
  have hinside := marked_graph_inside h
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : n+1≠0))
    isPreconnected_Ioc (right_mem_Ioc.mpr ha.2) hX.cont hX.center
    (fun q hq => (hX.mark q hq).period)
  refine ⟨a,X,ha,?_,?_,hinside,?_,?_,?_⟩
  · rwa [pow_succ] at hX
  · rwa [pow_succ] at hmin
  · intro t ht j he
    have hper' : IsPeriodicPt (fun z => t*f z) (2^(n+1)) (X t) :=
      (hX.mark t (Ioo_subset_Ioc_self ht)).fixed
    have hh := hper'.apply_iterate j
    rw [he] at hh
    exact ht.2.not_ge (hfirst.2 ⟨ha.1.trans_lt ht.1,hh⟩)
  · obtain ⟨q,hq,hmem,ht⟩ := exists_seq_strictAnti_tendsto' ha.2
    obtain ⟨x,hx,φ,hφ,hy⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).tendsto_subseq
      (x:=X ∘ q) (fun j => Ioo_subset_Icc_self (hinside _ (Ioo_subset_Ioc_self (hmem j))))
    exact ⟨x,hx,q ∘ φ,hq.comp_strictMono hφ,fun j => hmem _,ht.comp hφ.tendsto_atTop,hy⟩
  · intro q x hq hl hy
    have hlim := stable_boundary_limit h.smooth hX ha.1 hmin hq hl hy
    rwa [pow_succ] at hlim

#print axioms daughter_from_center
end
end FeigenbaumTangency.LanfordFlipBox
