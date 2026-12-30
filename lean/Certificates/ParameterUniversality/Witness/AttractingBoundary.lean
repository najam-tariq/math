import Witness.MaximalAttractingArc
import Witness.DoubledEndpoint

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

variable {f X : ℝ→ℝ} {n m : ℕ} {a b c p x : ℝ} {q : ℕ→ℝ}

theorem extend_from_limit (hf : ContDiff ℝ shapeSmoothOrder f) (hm : 0 < m)
    (hp : p<a) (h : StableArc f m c b (Ioc a b) X)
    (hq : ∀ j, q j∈Ioc a b) (hl : Tendsto q atTop (𝓝 a))
    (hy : Tendsto (X ∘ q) atTop (𝓝 x)) (hx : StableMark f m a x) :
    ∃ l∈Reaches f m c b p, l<a := by
  obtain ⟨Y,_,hY,hU⟩ := stable_germ hf hm hx
  obtain ⟨l,r,har,hg⟩ := hY.exists_Ioo_subset
  obtain ⟨t,ht,hta⟩ := exists_between (max_lt hp har.1)
  obtain ⟨j,hj,he⟩ := ((hl.eventually (gt_mem_nhds har.2)).and
    ((hl.prodMk_nhds hy).eventually hU)).exists
  have hqj := hq j
  have heq : Y (q j)=X (q j) := he (h.mark _ hqj).fixed
  have hs : Icc (q j) b⊆Ioc a b := fun _ hz => ⟨hqj.1.trans_le hz.1,hz.2⟩
  refine ⟨t,(h.restrict hs).join (hta.trans hqj.1).le hqj.2 ((le_max_left _ _).trans ht.le) heq
    (fun u hu => hg ⟨((le_max_right _ _).trans_lt ht).trans_le hu.1,hu.2.trans_lt hj⟩),hta⟩

/-- If the stable continuation ends before reaching the preceding
center, every accumulation point is neutral. On period loss the
half period and the negative sign of its multiplier are forced. -/
theorem stable_boundary_limit (hf : ContDiff ℝ shapeSmoothOrder f)
    (h : StableArc f (2^(n+1)) c b (Ioc a b) X) (ha : p≤a)
    (hmin : ∀ l∈Reaches f (2^(n+1)) c b p, a≤l)
    (hq : ∀ j, q j∈Ioc a b) (hl : Tendsto q atTop (𝓝 a))
    (hy : Tendsto (X ∘ q) atTop (𝓝 x)) :
    (minimalPeriod (fun z => a*f z) x=2^(n+1) ∧
      |cycleSlope f (2^(n+1)) (a,x)|≤1 ∧
      (a=p ∨ |cycleSlope f (2^(n+1)) (a,x)|=1)) ∨
    (minimalPeriod (fun z => a*f z) x=2^n ∧ cycleSlope f (2^n) (a,x)= -1 ∧
      cycleSlope f (2^(n+1)) (a,x)=1) := by
  rcases dyadic_period_limit (n:=n) hf hl hy (fun j => (h.mark _ (hq j)).period) with hper|hdrop
  · have hD : |cycleSlope f (2^(n+1)) (a,x)|≤1 :=
      le_of_tendsto ((cycleSlope_continuous hf (2^(n+1))).abs.continuousAt.tendsto.comp
        (hl.prodMk_nhds hy)) (.of_forall fun j => (h.mark _ (hq j)).stable.le)
    refine Or.inl ⟨hper,hD,?_⟩
    rcases ha.eq_or_lt with e|e
    · exact .inl e.symm
    right
    refine hD.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨l,hll,hla⟩ := extend_from_limit hf (by positivity) e h hq hl hy ⟨hper,hlt⟩
    exact hla.not_ge (hmin l hll)
  · exact .inr hdrop

#print axioms extend_from_limit
#print axioms stable_boundary_limit
end
end FeigenbaumTangency.LanfordFlipBox
