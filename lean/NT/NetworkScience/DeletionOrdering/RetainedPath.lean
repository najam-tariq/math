import NT.NetworkScience.DeletionOrdering.MatchingPath
import NT.NetworkScience.DeletionOrdering.Retention

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

variable {n : ℕ} {M : Counts}

def retainedGraph (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool) :
    SimpleGraph (Vertex n) where
  Adj v w := (underlying p).Adj v w ∧ χ v ∧ χ w
  symm := fun _ _ h => ⟨(underlying p).symm h.1,h.2.2,h.2.1⟩
  loopless.irrefl := fun _ h => h.1.1 rfl

instance (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool) :
    DecidableRel (retainedGraph p χ).Adj := fun _ _ => Classical.propDecidable _

lemma retainedGraph_le (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool) :
    retainedGraph p χ ≤ underlying p := fun _ _ h => h.1

theorem retained_degree_le_five (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (v : Vertex n) : (retainedGraph p χ).degree v ≤ 5 :=
  (SimpleGraph.degree_le_of_le (retainedGraph_le p χ)).trans
    ((underlying_degree_le p v).trans (degree_bound v.1))

/-- The unweighted trace count in an actual sampled retained graph. -/
def pathCount (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool) :
    ℕ→Finset (Vertex n)→Stub n→ℝ
  | 0, _, _ => 1
  | d+1, visited, a =>
    let b := p.1 a
    if owner b ∈ visited then 0 else
      if χ (owner b) then
        ∑ c ∈ outgoing b, pathCount p χ d (insert (owner b) visited) c
      else 0

lemma pathCount_nonneg (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (d : ℕ) (visited : Finset (Vertex n)) (a : Stub n) :
    0 ≤ pathCount p χ d visited a := by
  induction d generalizing visited a with
  | zero => exact zero_le_one
  | succ d ih =>
    by_cases hv : owner (p.1 a) ∈ visited
    · simp [pathCount,hv]
    · by_cases hb : χ (owner (p.1 a))
      · simpa only [pathCount,hv,hb,if_false,if_true] using
          Finset.sum_nonneg (fun c (_ : c ∈ outgoing (p.1 a)) => ih (insert (owner (p.1 a)) visited) c)
      · simp [pathCount,hv,hb]

/-- Exact conditional expectation of the sampled count under the
independent retention distribution. -/
theorem pathCount_expectation (p : Match.Full (stubColor (n := n)) M) (s : Type3→ℝ) :
    ∀ d (visited : Finset (Vertex n)) (a : Stub n),
      (∑ χ : Vertex n→Bool, Retention.weight (fun v => s v.1) visited χ *
        pathCount p χ d visited a) = pathMass p s d visited a := by
  intro d
  induction d with
  | zero =>
    intro visited a
    simp only [pathCount,pathMass,mul_one]
    exact Retention.weight_sum (fun v : Vertex n => s v.1) visited
  | succ d ih =>
    intro visited a
    let b := p.1 a
    by_cases hb : owner b ∈ visited
    · have h' : owner (p.1 a) ∈ visited := hb
      simp [pathCount,pathMass,h']
    · have h' : owner (p.1 a) ∉ visited := hb
      simp only [pathCount,pathMass,h',if_false]
      rw [Retention.expectation_fresh_coin (fun v : Vertex n => s v.1) visited h'
        (fun χ => ∑ c ∈ outgoing (p.1 a), pathCount p χ d (insert (owner (p.1 a)) visited) c)]
      apply congrArg (fun z : ℝ => s (stubColor b)*z)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => ih _ _)

/-- A long simple walk has an actual stub trace in the sampled
matching. The no-revisit test excludes exactly the back edge when
continuing the walk. -/
theorem path_witness_of_walk (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool) :
    ∀ d (visited : Finset (Vertex n)) {u v : Vertex n} (W : (retainedGraph p χ).Walk u v),
      W.IsPath → d < W.length → u ∈ visited →
      (∀ x ∈ W.support.tail, x ∉ visited) →
      ∃ a ∈ owned u, owner (p.1 a) ∉ visited ∧ 1 ≤ pathCount p χ d visited a := by
  intro d
  induction d with
  | zero =>
    intro visited u v W hp hlen hu hvis
    cases W with
    | nil => simp at hlen
    | @cons u x v h P =>
      obtain ⟨a,ha,hb⟩ := h.1.2
      refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,?_ ,le_rfl⟩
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
      have hdis (y : Vertex n) (hy : y ∈ P.support.tail) : y ∉ insert x visited := by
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
      have hout : c∈outgoing (p.1 a) := by
        unfold outgoing
        rw [hb]
        exact Finset.mem_erase.mpr ⟨hne,hc⟩
      refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,hb.symm ▸ hx,?_⟩
      have hsum := hcount.trans (Finset.single_le_sum
        (s := outgoing (p.1 a))
        (f := fun c => pathCount p χ d (insert x visited) c)
        (fun c _ => pathCount_nonneg p χ d (insert x visited) c) hout)
      simpa only [pathCount,hb,hx,h.2.2,if_false,if_true] using hsum

def rootCount (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (d : ℕ) (v : Vertex n) : ℝ :=
  if χ v then ∑ a∈owned v, pathCount p χ d {v} a else 0

lemma rootCount_nonneg (p : Match.Full (stubColor (n := n)) M) (χ : Vertex n→Bool)
    (d : ℕ) (v : Vertex n) : 0 ≤ rootCount p χ d v := by
  unfold rootCount
  split
  · exact Finset.sum_nonneg (fun a _ => pathCount_nonneg p χ d {v} a)
  · exact le_rfl

/-- A vertex counted by the graph's bounded-radius event has at least
one live trace. The extra edge in a walk of distance > d ensures
that there is an available continuation stub. -/
theorem distant_indicator_le_rootCount (p : Match.Full (stubColor (n := n)) M)
    (χ : Vertex n→Bool) (d : ℕ) (v : Vertex n) :
    (if v∈FiniteGraph.distant (retainedGraph p χ) d then (1:ℝ) else 0) ≤ rootCount p χ d v := by
  split_ifs with h
  · obtain ⟨w,hreach,hd⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨P,hp,hlen⟩ := hreach.exists_path_of_dist
    have hl : d < P.length := hlen.symm ▸ hd
    have hv : χ v := by
      cases P with
      | nil => simp at hl
      | cons h _ => exact h.2.1
    have hvis (x : Vertex n) (hx : x∈P.support.tail) : x∉({v}:Finset (Vertex n)) := by
      simp only [Finset.mem_singleton]
      rintro rfl
      have hs := hp.support_nodup
      rw [P.support_eq_cons,List.nodup_cons] at hs
      exact hs.1 hx
    obtain ⟨a,ha,_,hc⟩ := path_witness_of_walk p χ d {v} P hp hl (Finset.mem_singleton_self _) hvis
    unfold rootCount
    rw [if_pos hv]
    exact hc.trans (Finset.single_le_sum (fun c _ => pathCount_nonneg p χ d {v} c) ha)
  · exact rootCount_nonneg p χ d v

theorem rootCount_expectation (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→ℝ) (d : ℕ) (v : Vertex n) :
    (∑ χ : Vertex n→Bool, Retention.weight (fun w => s w.1) ∅ χ * rootCount p χ d v) =
      s v.1 * ∑ a ∈ owned v, pathMass p s d {v} a := by
  unfold rootCount
  rw [Retention.expectation_fresh_coin (fun w : Vertex n => s w.1) ∅ (Finset.notMem_empty v)
    (fun χ => ∑ a ∈ owned v, pathCount p χ d {v} a)]
  refine congrArg (fun z : ℝ => s v.1*z) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => pathCount_expectation p s d {v} a)

#print axioms distant_indicator_le_rootCount
#print axioms rootCount_expectation

#print axioms retained_degree_le_five
#print axioms pathCount_expectation

end Pairing
end
end Newman
