import NT.NetworkScience.CascadeWindows.TreeActivation

open scoped Function

namespace Watts

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsVulnerable (φ : V → ℝ) (v : V) : Prop :=
  0 < G.degree v ∧ φ v ≤ cut (G.degree v)

noncomputable abbrev vulnerableAfter (φ : V → ℝ) (seed : V) (n : ℕ) : Finset V :=
  (vulnerableStep G φ)^[n] ({seed} : Finset V)

theorem vulnerable_inflation (φ : V → ℝ) (A : Finset V) : A ⊆ vulnerableStep G φ A := by
  classical
  exact Finset.subset_union_left

theorem vulnerable_step_neighbor {φ : V → ℝ} {A : Finset V} {u v : V}
    (hu : u∈A) (hvu : G.Adj v u) (hv : IsVulnerable G φ v) :
    v∈vulnerableStep G φ A := by
  classical
  have hp : 0 < activeCount G A v := card_pos.mpr ⟨u,(neighbor_in_active_iff G A v u).mpr ⟨hvu,hu⟩⟩
  simp only [vulnerableStep,mem_union,mem_filter,mem_univ,true_and]
  exact Or.inr ⟨hv.1,hp,hv.2⟩

/-- A vertex first activated in round n+1 of the vulnerable process
comes with a simple path of length n+1. The path uses only active
vertices and every non-seed vertex on it is vulnerable. -/
theorem vulnerable_first_round_path (φ : V → ℝ) (seed : V) (n : ℕ) :
    ∀ v ∈ vulnerableAfter G φ seed (n+1), v ∉ vulnerableAfter G φ seed n →
      ∃ p : G.Walk seed v, p.IsPath ∧ p.length=n+1 ∧
        (∀ w∈p.support, w∈vulnerableAfter G φ seed (n+1)) ∧
        (∀ w∈p.support, w≠seed → IsVulnerable G φ w) := by
  classical
  induction n with
  | zero =>
    intro v hv hv₀
    have hh : v ∈ vulnerableStep G φ {seed} := hv
    have hnt : v ∉ ({seed} : Finset V) := hv₀
    simp only [vulnerableStep,mem_union,mem_filter,mem_univ,true_and,hnt,false_or] at hh
    obtain ⟨u,hu⟩ := card_pos.mp hh.2.1
    obtain ⟨hadj,he⟩ := (neighbor_in_active_iff G {seed} v u).mp hu
    have hu' : u=seed := mem_singleton.mp he
    subst u
    let p : G.Walk seed v := Walk.nil.concat hadj.symm
    have hvne : v≠seed := hadj.ne
    have hp : p.IsPath := by
      apply Walk.IsPath.concat (p:=Walk.nil) (by simp)
      simp [hvne]
    have hmem (w : V) (hw : w ∈ p.support) : w=seed ∨ w=v := by simp [p] at hw; exact hw
    refine ⟨p,hp,by simp [p],?_,?_⟩
    · intro w hw
      rcases hmem w hw with rfl|rfl
      · exact vulnerable_inflation G φ _ (mem_singleton_self _)
      · exact hv
    · intro w hw hws
      rcases hmem w hw with he|rfl
      · exact (hws he).elim
      · exact ⟨hh.1,hh.2.2⟩
  | succ n ih =>
    intro v hv hv₀
    have he : vulnerableAfter G φ seed (n+1+1) =
        vulnerableStep G φ (vulnerableAfter G φ seed (n+1)) := Function.iterate_succ_apply' _ _ _
    have ht : 0 < G.degree v ∧ 0 < activeCount G (vulnerableAfter G φ seed (n+1)) v ∧
        φ v ≤ cut (G.degree v) := by
      simpa only [he,vulnerableStep,mem_union,mem_filter,mem_univ,true_and,hv₀,false_or] using hv
    obtain ⟨u,hu⟩ := card_pos.mp ht.2.1
    obtain ⟨hadj,hum⟩ := (neighbor_in_active_iff G _ _ _).mp hu
    have hprev : u ∉ vulnerableAfter G φ seed n := by
      intro hp
      apply hv₀
      have he₀ : vulnerableAfter G φ seed (n+1) = vulnerableStep G φ (vulnerableAfter G φ seed n) :=
        Function.iterate_succ_apply' _ _ _
      rw [he₀]
      exact vulnerable_step_neighbor G hp hadj ⟨ht.1,ht.2.2⟩
    obtain ⟨p,hp,hlen,hs,hl⟩ := ih u hum hprev
    have hnot : v ∉ p.support := fun h => hv₀ (hs v h)
    refine ⟨p.concat hadj.symm,hp.concat hnot _,by simp [hlen],?_,?_⟩
    · intro w hw
      rw [Walk.support_concat,List.concat_eq_append,List.mem_append,List.mem_singleton] at hw
      rcases hw with h|rfl
      · rw [he]; exact vulnerable_inflation G φ _ (hs w h)
      · exact hv
    · intro w hw hws
      rw [Walk.support_concat,List.concat_eq_append,List.mem_append,List.mem_singleton] at hw
      rcases hw with h|rfl
      · exact hl w h hws
      · exact ⟨ht.1,ht.2.2⟩

/-- A vulnerable path activates all the way to its endpoint even
in a graph that is not tree-like. Previously active vertices can
be used without any vulnerability condition. -/
theorem vulnerable_walk_reaches (φ : V → ℝ) (seed : V) {u v : V}
    (p : G.Walk u v) (n : ℕ) (hu : u∈activeAfter G φ seed n)
    (h : ∀ w∈p.support, w∈activeAfter G φ seed n ∨ IsVulnerable G φ w) :
    v∈activeAfter G φ seed (p.length+n) := by
  classical
  induction p generalizing n with
  | nil => simpa using hu
  | @cons u a v hadj q ih =>
    have he : activeAfter G φ seed (n+1) = fractionalStep G φ (activeAfter G φ seed n) :=
      Function.iterate_succ_apply' _ _ _
    have hsub : activeAfter G φ seed n ⊆ activeAfter G φ seed (n+1) := by
      rw [he]; exact fractional_inflation G φ _
    have ha : a∈activeAfter G φ seed (n+1) := by
      rcases h a (by simp) with ha|ha
      · exact hsub ha
      · have hp : 0 < activeCount G (activeAfter G φ seed n) a :=
          card_pos.mpr ⟨_,(neighbor_in_active_iff G _ _ _).mpr ⟨hadj.symm,hu⟩⟩
        rw [he]
        simp only [fractionalStep,mem_union,mem_filter,mem_univ,true_and]
        refine Or.inr ⟨ha.1,ha.2.trans ?_⟩
        unfold cut
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (show 1 ≤ _ from hp)) (by positivity)
    have hw (w : V) (hw : w∈q.support) :
        w∈activeAfter G φ seed (n+1) ∨ IsVulnerable G φ w :=
      (h w (by simp [hw])).imp (fun hx => hsub hx) id
    rw [Walk.length_cons,show q.length+1+n=q.length+(n+1) by omega]
    exact ih (n+1) ha hw

theorem stay_if_no_new (φ : V → ℝ) (seed : V) {n : ℕ}
    (hfix : activeAfter G φ seed (n+1) = activeAfter G φ seed n) :
    ∀ m≥n, activeAfter G φ seed m = activeAfter G φ seed n := by
  have h : Function.IsFixedPt (fractionalStep G φ) (activeAfter G φ seed n) := by
    simpa only [activeAfter,Function.iterate_succ_apply'] using hfix
  intro m hm
  have he : m=m-n+n := (Nat.sub_add_cancel hm).symm
  rw [he,activeAfter,Function.iterate_add_apply]
  exact (h.iterate (m-n)).eq

/-- If no length-r vulnerable path starts at the seed in the
acyclic radius-r ball, the actual finite cascade has stabilized
by round r-1. Long-range contacts cannot start a later round. -/
theorem cascade_stops_under_unique_paths (φ : V → ℝ) (hφ : ∀ v, 0 < φ v)
    (seed : V) (n : ℕ) (hunique : UniqueShortPaths G seed (n+1))
    (hquiet : ¬∃ v, ∃ p : G.Walk seed v, p.IsPath ∧ p.length=n+1 ∧
      ∀ w∈p.support, w≠seed → IsVulnerable G φ w) :
    ∀ m≥n, activeAfter G φ seed m = activeAfter G φ seed n := by
  classical
  apply stay_if_no_new
  have ht := cascade_eq_vulnerable_of_unique_paths G φ hφ seed hunique
  rw [ht (n+1) le_rfl,ht n (Nat.le_succ n)]
  apply le_antisymm
  · intro v hv
    by_contra h
    obtain ⟨p,hp,hl,_,hm⟩ := vulnerable_first_round_path G φ seed n v hv h
    exact hquiet ⟨v,p,hp,hl,hm⟩
  · rw [Function.iterate_succ_apply']
    exact vulnerable_inflation G φ _

theorem tree_cascade_stops_without_path (φ : V → ℝ) (hφ : ∀ v, 0 < φ v)
    (seed : V) (n : ℕ) (hacyclic : (G.induce (explorationBall G seed (n+1))).IsAcyclic)
    (hquiet : ¬∃ v, ∃ p : G.Walk seed v, p.IsPath ∧ p.length=n+1 ∧
      ∀ w∈p.support, w≠seed → IsVulnerable G φ w) :
    ∀ m≥n, activeAfter G φ seed m = activeAfter G φ seed n :=
  cascade_stops_under_unique_paths G φ hφ seed n
    (uniqueShortPaths_of_acyclic G seed (n+1) hacyclic) hquiet

#print axioms tree_cascade_stops_without_path
#print axioms vulnerable_walk_reaches

end Watts
