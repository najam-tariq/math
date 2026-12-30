import NT.NetworkScience.CascadeWindows.Activation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Function

namespace Watts

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable abbrev activeAfter (φ : V → ℝ) (seed : V) (n : ℕ) : Finset V :=
  (fractionalStep G φ)^[n] ({seed} : Finset V)

/-- Propagation which permits only one-neighbor-vulnerable vertices,
besides the initially active seed. -/
noncomputable def vulnerableStep (φ : V → ℝ) (A : Finset V) : Finset V := by
  classical
  exact A ∪ univ.filter (fun v =>
    0 < G.degree v ∧ 0 < activeCount G A v ∧ φ v ≤ cut (G.degree v))

theorem neighbor_in_active_iff (A : Finset V) (v u : V) :
    u ∈ G.neighborFinset v ∩ A ↔ G.Adj v u ∧ u ∈ A := by
  simp

theorem positive_count_of_meets {φ : V → ℝ} (hφ : ∀ v, 0 < φ v)
    {A : Finset V} {v : V} (h :
      φ v ≤ (activeCount G A v : ℝ) / (G.degree v : ℝ)) :
    0 < activeCount G A v := by
  by_contra! hz
  have he : activeCount G A v = 0 := by omega
  have hn : φ v ≤ 0 := by simpa [he] using h
  exact (not_le_of_gt (hφ v)) hn

theorem active_paths (φ : V → ℝ) (hφ : ∀ v, 0 < φ v) (seed : V) (n : ℕ) :
    ∀ v ∈ activeAfter G φ seed n, ∃ p : G.Walk seed v,
      p.IsPath ∧ p.length ≤ n ∧ ∀ w ∈ p.support, w ∈ activeAfter G φ seed n := by
  classical
  induction n with
  | zero =>
    intro v hv
    have he : v=seed := by simpa [activeAfter] using hv
    subst v
    exact ⟨.nil,by simp,by simp,by simp [activeAfter]⟩
  | succ n ih =>
    have he : activeAfter G φ seed (n+1) = fractionalStep G φ (activeAfter G φ seed n) :=
      Function.iterate_succ_apply' _ _ _
    have hsub : activeAfter G φ seed n ⊆ activeAfter G φ seed (n+1) := by
      rw [he]
      exact fractional_inflation G φ _
    intro v hv
    by_cases hv₀ : v ∈ activeAfter G φ seed n
    · obtain ⟨p,hp,hlen,hs⟩ := ih v hv₀
      exact ⟨p,hp,hlen.trans (Nat.le_succ n),fun w hw => hsub (hs w hw)⟩
    · have ht : 0 < G.degree v ∧ φ v ≤ (activeCount G (activeAfter G φ seed n) v : ℝ) /
              (G.degree v : ℝ) := by
        simpa only [he,fractionalStep,mem_union,hv₀,false_or,mem_filter,mem_univ,true_and] using hv
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (positive_count_of_meets G hφ ht.2)
      obtain ⟨hadj,hum⟩ := (neighbor_in_active_iff G _ _ _).mp hu
      obtain ⟨p,hp,hlen,hs⟩ := ih u hum
      have hnot : v ∉ p.support := fun h => hv₀ (hs v h)
      refine ⟨p.concat hadj.symm,hp.concat hnot _,?_,?_⟩
      · simpa only [Walk.length_concat] using Nat.succ_le_succ hlen
      · intro w hw
        rw [Walk.support_concat,List.concat_eq_append,List.mem_append,List.mem_singleton] at hw
        exact hw.elim (fun h => hsub (hs w h)) (fun h => h.symm ▸ hv)

/-- A radius specified by walks: repetitions are harmless in the definition. -/
def explorationBall (seed : V) (radius : ℕ) : Set V :=
  {v | ∃ p : G.Walk seed v, p.length ≤ radius}

omit [Fintype V] [DecidableRel G.Adj] in
theorem walk_support_in_explorationBall {seed v : V} {radius : ℕ}
    (p : G.Walk seed v) (hp : p.length ≤ radius) :
    ∀ w ∈ p.support, w ∈ explorationBall G seed radius := by
  classical
  intro w hw
  exact ⟨p.takeUntil w hw,(p.length_takeUntil_le hw).trans hp⟩

/-- A weaker local hypothesis than acyclicity of the whole ball: there
are no distinct simple paths of length at most r from the same seed to
the same endpoint. -/
def UniqueShortPaths (seed : V) (r : ℕ) : Prop :=
  ∀ (v : V) (p q : G.Walk seed v), p.IsPath → q.IsPath →
    p.length ≤ r → q.length ≤ r → p=q

omit [Fintype V] [DecidableRel G.Adj] in
theorem uniqueShortPaths_of_acyclic (seed : V) (r : ℕ)
    (hacyclic : (G.induce (explorationBall G seed r)).IsAcyclic) :
    UniqueShortPaths G seed r := by
  classical
  intro v p q hp hq hpLen hqLen
  let B := explorationBall G seed r
  have hpb := walk_support_in_explorationBall G p hpLen
  have hqb := walk_support_in_explorationBall G q hqLen
  have hpi : (p.induce B hpb).IsPath := by
    rw [← Walk.map_induce (s:=B) p hpb] at hp
    exact hp.of_map
  have hqi : (q.induce B hqb).IsPath := by
    rw [← Walk.map_induce (s:=B) q hqb] at hq
    exact hq.of_map
  have he : p.induce B hpb = q.induce B hqb :=
    congrArg Subtype.val (hacyclic.path_unique ⟨_,hpi⟩ ⟨_,hqi⟩)
  have hm := congrArg (fun a : (G.induce B).Walk _ _ => a.map (Embedding.induce B).toHom) he
  simpa only [Walk.map_induce] using hm

/-- At a previously unseen vertex, two active neighbors would give two
distinct paths from the seed, within the radius explored at this step. -/
theorem at_most_one_active_neighbor_of_unique (φ : V → ℝ) (hφ : ∀ v, 0 < φ v)
    {seed v : V} {t r : ℕ} (htr : t+1 ≤ r)
    (hunique : UniqueShortPaths G seed r)
    (hv : v ∉ activeAfter G φ seed t) :
    activeCount G (activeAfter G φ seed t) v ≤ 1 := by
  classical
  unfold activeCount
  apply Finset.card_le_one_iff.mpr
  intro u w hu hw
  obtain ⟨hvu,hua⟩ := (neighbor_in_active_iff G _ _ _).mp hu
  obtain ⟨hvw,hwa⟩ := (neighbor_in_active_iff G _ _ _).mp hw
  obtain ⟨p,hp,hplen,hps⟩ := active_paths G φ hφ seed t u hua
  obtain ⟨q,hq,hqlen,hqs⟩ := active_paths G φ hφ seed t w hwa
  have hpv : v ∉ p.support := fun h => hv (hps v h)
  have hqv : v ∉ q.support := fun h => hv (hqs v h)
  have he := hunique v (p.concat hvu.symm) (q.concat hvw.symm)
    (hp.concat hpv _) (hq.concat hqv _)
    (by rw [Walk.length_concat]; omega) (by rw [Walk.length_concat]; omega)
  have hf := congrArg (fun a : G.Walk seed v => a.penultimate) he
  simpa only [Walk.penultimate_concat] using hf

/-- Through the last tree-like layer, the actual fractional cascade is
exactly the process that accepts only one-neighbor-vulnerable vertices.
The graph is only required to be acyclic in the explored ball. -/
theorem cascade_eq_vulnerable_of_unique_paths (φ : V → ℝ) (hφ : ∀ v, 0 < φ v)
    (seed : V) {r : ℕ} (hunique : UniqueShortPaths G seed r) :
    ∀ t ≤ r, activeAfter G φ seed t = (vulnerableStep G φ)^[t] ({seed} : Finset V) := by
  classical
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he : activeAfter G φ seed (t+1) = fractionalStep G φ (activeAfter G φ seed t) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,Function.iterate_succ_apply',← ih (Nat.le_of_succ_le ht)]
    ext v
    simp only [fractionalStep,vulnerableStep,mem_union,mem_filter,mem_univ,true_and]
    by_cases hv : v ∈ activeAfter G φ seed t
    · simp [hv]
    · rw [or_iff_right hv,or_iff_right hv]
      constructor
      · rintro ⟨hdegree,hthreshold⟩
        have hpos := positive_count_of_meets G hφ hthreshold
        have hone : activeCount G (activeAfter G φ seed t) v = 1 := by
          have hle := at_most_one_active_neighbor_of_unique G φ hφ ht hunique hv
          omega
        exact ⟨hdegree,hpos,by simpa [hone,cut] using hthreshold⟩
      · rintro ⟨hdegree,hcount,hcut⟩
        refine ⟨hdegree,hcut.trans ?_⟩
        unfold cut
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (show 1 ≤ activeCount G (activeAfter G φ seed t) v by omega))
          (by positivity)

theorem cascade_eq_vulnerable_before_cycle (φ : V → ℝ) (hφ : ∀ v, 0 < φ v)
    (seed : V) {r : ℕ} (hacyclic : (G.induce (explorationBall G seed r)).IsAcyclic) :
    ∀ t ≤ r, activeAfter G φ seed t = (vulnerableStep G φ)^[t] ({seed} : Finset V) :=
  cascade_eq_vulnerable_of_unique_paths G φ hφ seed (uniqueShortPaths_of_acyclic G seed r hacyclic)

#print axioms cascade_eq_vulnerable_of_unique_paths
#print axioms cascade_eq_vulnerable_before_cycle

end Watts
