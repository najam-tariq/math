import NT.NetworkScience.DeletionOrdering.ColoredTrace
import NT.NetworkScience.DeletionOrdering.FiniteAbsence
import NT.NetworkScience.DeletionOrdering.Retention

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace ColoredTrace

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V] (L : Layout A V) {M : Pairing.Counts}

def underlying (p : Match.Full L.stubColor M) : SimpleGraph V where
  Adj u v := u≠v ∧ ∃ a, L.owner a=u ∧ L.owner (p.1 a)=v
  symm := by
    rintro u v ⟨hne,a,ha,hb⟩
    refine ⟨hne.symm,p.1 a,hb,?_⟩
    rwa [p.2.involutive]
  loopless.irrefl := fun _ h => h.1 rfl

instance (p : Match.Full L.stubColor M) : DecidableRel (underlying L p).Adj :=
  fun _ _ => Classical.propDecidable _

theorem underlying_degree_le (p : Match.Full L.stubColor M) (v : V) :
    (underlying L p).degree v≤degree (L.vertexType v) := by
  have h : (underlying L p).neighborFinset v ⊆ (L.owned v).image (fun a => L.owner (p.1 a)) := by
    intro w hw
    obtain ⟨_,a,ha,hb⟩ := ((underlying L p).mem_neighborFinset v w).mp hw
    exact Finset.mem_image.mpr ⟨a,(mem_owned L _ _).mpr ha,hb⟩
  have hh : (L.owned v).card=degree (L.vertexType v) := L.card_owned v
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← hh]
  exact (Finset.card_le_card h).trans Finset.card_image_le

def retainedGraph (p : Match.Full L.stubColor M) (χ : V→Bool) :
    SimpleGraph V where
  Adj v w := (underlying L p).Adj v w ∧ χ v ∧ χ w
  symm := fun _ _ h => ⟨(underlying L p).symm h.1,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => h.1.1 rfl

instance (p : Match.Full L.stubColor M) (χ : V→Bool) :
    DecidableRel (retainedGraph L p χ).Adj := fun _ _ => Classical.propDecidable _

lemma retainedGraph_le (p : Match.Full L.stubColor M) (χ : V→Bool) :
    retainedGraph L p χ ≤ underlying L p := fun _ _ h => h.1

theorem retained_degree_le_five (p : Match.Full L.stubColor M) (χ : V→Bool)
    (v : V) : (retainedGraph L p χ).degree v ≤ 5 :=
  (SimpleGraph.degree_le_of_le (retainedGraph_le L p χ)).trans
    ((underlying_degree_le L p v).trans (Pairing.degree_bound (L.vertexType v)))

/-- The unweighted trace count in an actual sampled retained graph. -/
def pathCount (p : Match.Full L.stubColor M) (χ : V→Bool) :
    ℕ→Finset V→A→ℝ
  | 0, _, _ => 1
  | d+1, visited, a =>
    let b := p.1 a
    if L.owner b ∈ visited then 0 else
      if χ (L.owner b) then
        ∑ c ∈ outgoing L b, pathCount p χ d (insert (L.owner b) visited) c
      else 0

lemma pathCount_nonneg (p : Match.Full L.stubColor M) (χ : V→Bool)
    (d : ℕ) (visited : Finset V) (a : A) :
    0 ≤ pathCount L p χ d visited a := by
  induction d generalizing visited a with
  | zero => exact zero_le_one
  | succ d ih =>
    by_cases hv : L.owner (p.1 a) ∈ visited
    · simp [pathCount,hv]
    · by_cases hb : χ (L.owner (p.1 a))
      · simpa only [pathCount,hv,hb,if_false,if_true] using
          Finset.sum_nonneg (fun c (_ : c ∈ outgoing L (p.1 a)) => ih (insert (L.owner (p.1 a)) visited) c)
      · simp [pathCount,hv,hb]

/-- Exact conditional expectation of the sampled count under the
independent retention distribution. -/
theorem pathCount_expectation (p : Match.Full L.stubColor M) (s : Type3→ℝ) :
    ∀ d (visited : Finset V) (a : A),
      (∑ χ : V→Bool, Retention.weight (fun v => s (L.vertexType v)) visited χ *
        pathCount L p χ d visited a) = pathMass L p s d visited a := by
  intro d
  induction d with
  | zero =>
    intro visited a
    simp only [pathCount,pathMass,mul_one]
    exact Retention.weight_sum (fun v : V => s (L.vertexType v)) visited
  | succ d ih =>
    intro visited a
    let b := p.1 a
    by_cases hb : L.owner b ∈ visited
    · have h' : L.owner (p.1 a) ∈ visited := hb
      simp [pathCount,pathMass,h']
    · have h' : L.owner (p.1 a) ∉ visited := hb
      simp only [pathCount,pathMass,h',if_false]
      rw [Retention.expectation_fresh_coin (fun v : V => s (L.vertexType v)) visited h'
        (fun χ => ∑ c ∈ outgoing L (p.1 a), pathCount L p χ d (insert (L.owner (p.1 a)) visited) c)]
      apply congrArg (fun z : ℝ => s (L.stubColor b)*z)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => ih _ _)

/-- A long simple walk has an actual stub trace in the sampled
matching. The no-revisit test excludes exactly the back edge when
continuing the walk. -/
theorem path_witness_of_walk (p : Match.Full L.stubColor M) (χ : V→Bool) :
    ∀ d (visited : Finset V) {u v : V} (W : (retainedGraph L p χ).Walk u v),
      W.IsPath → d < W.length → u ∈ visited →
      (∀ x ∈ W.support.tail, x ∉ visited) →
      ∃ a ∈ L.owned u, L.owner (p.1 a) ∉ visited ∧ 1 ≤ pathCount L p χ d visited a := by
  intro d
  induction d with
  | zero =>
    intro visited u v W hp hlen hu hvis
    cases W with
    | nil => simp at hlen
    | @cons u x v h P =>
      obtain ⟨a,ha,hb⟩ := h.1.2
      refine ⟨a,(mem_owned L _ _).mpr ha,?_ ,le_rfl⟩
      rw [hb]
      exact hvis x (by simpa only [SimpleGraph.Walk.support_cons,List.tail_cons] using P.start_mem_support)
  | succ d ih =>
    intro visited u v W hp hlen hu hvis
    cases W with
    | nil => simp at hlen
    | @cons u x v h P =>
      obtain ⟨a,ha,hb⟩ := h.1.2
      have hx : x ∉ visited :=
        hvis x (by simpa only [SimpleGraph.Walk.support_cons,List.tail_cons] using P.start_mem_support)
      have hp' : P.IsPath := hp.of_cons
      have hdis (y : V) (hy : y ∈ P.support.tail) : y ∉ insert x visited := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hyv
        · have hd := hp'.support_nodup
          rw [P.support_eq_cons,List.nodup_cons] at hd
          exact hd.1 hy
        · exact hvis y (by
            simp only [SimpleGraph.Walk.support_cons,List.tail_cons]
            exact List.mem_of_mem_tail hy) hyv
      have hlen' : d < P.length := Nat.lt_of_succ_lt_succ hlen
      obtain ⟨c,hc,hfresh,hcount⟩ :=
        ih (insert x visited) P hp' hlen' (Finset.mem_insert_self _ _) hdis
      have hne : c≠p.1 a := by
        intro he
        apply hfresh
        rw [he,p.2.involutive a,ha]
        exact Finset.mem_insert_of_mem hu
      have hout : c∈outgoing L (p.1 a) := by
        unfold outgoing
        rw [hb]
        exact Finset.mem_erase.mpr ⟨hne,hc⟩
      refine ⟨a,(mem_owned L _ _).mpr ha,hb.symm ▸ hx,?_⟩
      have hsum := hcount.trans (Finset.single_le_sum
        (s := outgoing L (p.1 a))
        (f := fun c => pathCount L p χ d (insert x visited) c)
        (fun c _ => pathCount_nonneg L p χ d (insert x visited) c) hout)
      simpa only [pathCount,hb,hx,h.2.2,if_false,if_true] using hsum

def rootCount (p : Match.Full L.stubColor M) (χ : V→Bool)
    (d : ℕ) (v : V) : ℝ :=
  if χ v then ∑ a∈L.owned v, pathCount L p χ d {v} a else 0

lemma rootCount_nonneg (p : Match.Full L.stubColor M) (χ : V→Bool)
    (d : ℕ) (v : V) : 0 ≤ rootCount L p χ d v := by
  unfold rootCount
  split
  · exact Finset.sum_nonneg (fun a _ => pathCount_nonneg L p χ d {v} a)
  · exact le_rfl

/-- A vertex counted by the graph's bounded-radius event has at least
one live trace. The extra edge in a walk of distance > d ensures
that there is an available continuation stub. -/
theorem distant_indicator_le_rootCount (p : Match.Full L.stubColor M)
    (χ : V→Bool) (d : ℕ) (v : V) :
    (if v∈FiniteGraph.distant (retainedGraph L p χ) d then (1:ℝ) else 0) ≤ rootCount L p χ d v := by
  split_ifs with h
  · obtain ⟨w,hreach,hd⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨P,hp,hlen⟩ := hreach.exists_path_of_dist
    have hl : d < P.length := hlen.symm ▸ hd
    have hv : χ v := by
      cases P with
      | nil => simp at hl
      | cons h _ => exact h.2.1
    have hvis (x : V) (hx : x∈P.support.tail) : x∉({v}:Finset V) := by
      simp only [Finset.mem_singleton]
      rintro rfl
      have hs := hp.support_nodup
      rw [P.support_eq_cons,List.nodup_cons] at hs
      exact hs.1 hx
    obtain ⟨a,ha,_,hc⟩ := path_witness_of_walk L p χ d {v} P hp hl (Finset.mem_singleton_self _) hvis
    unfold rootCount
    rw [if_pos hv]
    exact hc.trans (Finset.single_le_sum (fun c _ => pathCount_nonneg L p χ d {v} c) ha)
  · exact rootCount_nonneg L p χ d v

theorem rootCount_expectation (p : Match.Full L.stubColor M)
    (s : Type3→ℝ) (d : ℕ) (v : V) :
    (∑ χ : V→Bool, Retention.weight (fun w => s (L.vertexType w)) ∅ χ * rootCount L p χ d v) =
      s (L.vertexType v) * ∑ a ∈ L.owned v, pathMass L p s d {v} a := by
  unfold rootCount
  rw [Retention.expectation_fresh_coin (fun w : V => s (L.vertexType w)) ∅ (Finset.notMem_empty v)
    (fun χ => ∑ a ∈ L.owned v, pathCount L p χ d {v} a)]
  refine congrArg (fun z : ℝ => s (L.vertexType v)*z) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => pathCount_expectation L p s d {v} a)

#print axioms distant_indicator_le_rootCount
#print axioms rootCount_expectation

end ColoredTrace
end
end Newman
