import Mathlib

open Finset Set Filter
open scoped BigOperators Topology

namespace Newman
noncomputable section

namespace FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def within : ℕ → V → Finset V
  | 0, v => {v}
  | n+1, v => insert v ((G.neighborFinset v).biUnion (within n))

lemma mem_within {n : ℕ} {v w : V} :
    w∈within G n v ↔ ∃ p : G.Walk v w, p.length ≤ n := by
  induction n generalizing v w with
  | zero =>
    constructor
    · intro h
      have hw : w=v := Finset.mem_singleton.mp h
      subst w
      exact ⟨.nil,le_rfl⟩
    · rintro ⟨p,hp⟩
      cases p with
      | nil => exact Finset.mem_singleton_self _
      | cons h p => simp at hp
  | succ n ih =>
    constructor
    · intro h
      rw [within,Finset.mem_insert,Finset.mem_biUnion] at h
      rcases h with h | ⟨x,hx,hw⟩
      · subst w
        exact ⟨.nil,Nat.zero_le _⟩
      · obtain ⟨p,hp⟩ := (ih).mp hw
        exact ⟨.cons ((G.mem_neighborFinset v x).mp hx) p,Nat.succ_le_succ hp⟩
    · rintro ⟨p,hp⟩
      rw [within,Finset.mem_insert,Finset.mem_biUnion]
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ x _ h p =>
        refine Or.inr ⟨x,(G.mem_neighborFinset _ _).mpr h,ih.mpr ⟨p,?_⟩⟩
        exact Nat.le_of_succ_le_succ hp

def ballCap (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1+D*ballCap D n

lemma within_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (v : V) :
    (within G n v).card ≤ ballCap D n := by
  induction n generalizing v with
  | zero => simp [within,ballCap]
  | succ n ih =>
    calc
      _ ≤ ((G.neighborFinset v).biUnion (within G n)).card+1 :=
        Finset.card_insert_le _ _
      _ ≤ (∑ w ∈ G.neighborFinset v, (within G n w).card)+1 :=
        Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _w ∈ G.neighborFinset v, ballCap D n)+1 :=
        Nat.add_le_add_right (Finset.sum_le_sum fun w _ => ih w) 1
      _ ≤ ballCap D (n+1) := by
        rw [Finset.sum_const,nsmul_eq_mul,ballCap,add_comm 1,SimpleGraph.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hD v)) _

open scoped Classical in
def component (v : V) : Finset V := Finset.univ.filter (G.Reachable v)

open scoped Classical in
def distant (n : ℕ) : Finset V :=
  Finset.univ.filter (fun v => ∃ w, G.Reachable v w ∧ n < G.dist v w)

lemma component_eq {v u : V} (h : G.Reachable v u) : component G v = component G u := by
  classical
  ext w
  simp only [component,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨h.symm.trans,h.trans⟩

/-- Every vertex in a component larger than a bounded-degree radius cap
has a vertex farther than that radius in the same component. -/
theorem large_component_subset_distant (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (n : ℕ) (u : V) (hsize : ballCap D n < (component G u).card) :
    component G u ⊆ distant G n := by
  classical
  intro v hv
  have hrv : G.Reachable u v := (Finset.mem_filter.mp hv).2
  rw [distant,Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra! h
  have hsubset : component G v ⊆ within G n v := by
    intro w hw
    have hr : G.Reachable v w := (Finset.mem_filter.mp hw).2
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    exact (mem_within G).mpr ⟨p,hp.trans_le (h w hr)⟩
  rw [component_eq G hrv] at hsize
  exact (not_lt_of_ge ((Finset.card_le_card hsubset).trans (within_card_le G D hD n v))) hsize

/-- The exact fraction of vertices that can see beyond radius n. -/
def distantFraction (n : ℕ) : ℝ := (distant G n).card / (Fintype.card V : ℝ)

def hasLinearComponent (ε : ℝ) : Prop :=
  ∃ v : V, ε*(Fintype.card V:ℝ) ≤ (component G v).card

theorem distantFraction_lower_of_large (D : ℕ) (hD : ∀ v, G.degree v ≤ D) [Nonempty V]
    (n : ℕ) (ε : ℝ) (hcap : (ballCap D n:ℝ)<ε*(Fintype.card V:ℝ))
    (hG : hasLinearComponent G ε) : ε ≤ distantFraction G n := by
  obtain ⟨v,hv⟩ := hG
  have hc : ballCap D n < (component G v).card := by exact_mod_cast hcap.trans_le hv
  have hd := Finset.card_le_card (large_component_subset_distant G D hD n v hc)
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ hn).2
  exact hv.trans (by exact_mod_cast hd)

end FiniteGraph

open scoped Classical in
/-- For any finite graph ensemble, once the radius cap is smaller than
the prescribed component size, the giant event costs at least epsilon
times its mass in the expected fraction of distant vertices. -/
theorem finite_ensemble_markov {V Ω : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype Ω] (G : Ω→SimpleGraph V) [∀ o, DecidableRel (G o).Adj]
    (w : Ω→ℝ) (hw : ∀ o, 0≤w o)
    (D n : ℕ) (hD : ∀ o v, (G o).degree v≤D)
    (ε : ℝ) (hcap : (FiniteGraph.ballCap D n:ℝ) < ε*(Fintype.card V:ℝ)) :
    ε*(∑ o, if FiniteGraph.hasLinearComponent (G o) ε then w o else 0) ≤
      ∑ o, w o * FiniteGraph.distantFraction (G o) n := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  split_ifs with h
  · rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left
      (FiniteGraph.distantFraction_lower_of_large (G o) D (hD o) n ε hcap h) (hw o)
  · rw [mul_zero]
    exact mul_nonneg (hw o) (by unfold FiniteGraph.distantFraction; positivity)

open scoped Classical in
def linearProbability {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (G : Ω→SimpleGraph V) [∀ o, DecidableRel (G o).Adj]
    (w : Ω→ℝ) (ε : ℝ) : ℝ :=
  ∑ o, if FiniteGraph.hasLinearComponent (G o) ε then w o else 0

def expectedDistant {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
    (G : Ω→SimpleGraph V) [∀ o, DecidableRel (G o).Adj]
    (w : Ω→ℝ) (d : ℕ) : ℝ :=
  ∑ o, w o * FiniteGraph.distantFraction (G o) d

/-- A local convergence theorem can be used to exclude giant
components on the subcritical side. This implication does not assert
the input convergence for any particular matching ensemble. -/
theorem absence_of_giant_of_local_decay
    {V Ω : ℕ→Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (Ω n)]
    (G : ∀ n, Ω n→SimpleGraph (V n)) [∀ n o, DecidableRel (G n o).Adj]
    (w : ∀ n, Ω n→ℝ) (hw : ∀ n o, 0≤w n o)
    (D : ℕ) (hD : ∀ n o v, (G n o).degree v≤D)
    (hSize : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (g : ℕ→ℝ) (hLocal : ∀ d, Tendsto (fun n => expectedDistant (G n) (w n) d) atTop (𝓝 (g d)))
    (hDecay : Tendsto g atTop (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n => linearProbability (G n) (w n) ε) atTop (𝓝 0) := by
  classical
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (by
      unfold linearProbability
      exact Finset.sum_nonneg fun o _ => by split_ifs <;> simp [hw n o])
  · intro a ha
    have hsmall : ∀ᶠ d in atTop, g d < ε*a := (tendsto_order.1 hDecay).2 _ (mul_pos hε ha)
    obtain ⟨d,hd⟩ := hsmall.exists
    have hf : ∀ᶠ n in atTop, expectedDistant (G n) (w n) d < ε*a :=
      (tendsto_order.1 (hLocal d)).2 _ hd
    have hsize : ∀ᶠ n in atTop, (FiniteGraph.ballCap D d:ℝ) < ε*(Fintype.card (V n):ℝ) := by
      filter_upwards [hSize.eventually (eventually_gt_atTop ((FiniteGraph.ballCap D d:ℝ)/ε))] with n hn
      exact (div_lt_iff₀ hε).1 hn |>.trans_eq (mul_comm _ _)
    filter_upwards [hf,hsize] with n hn hs
    have hb := finite_ensemble_markov (G n) (w n) (hw n) D d (hD n) ε hs
    change ε * linearProbability (G n) (w n) ε ≤ expectedDistant (G n) (w n) d at hb
    exact lt_of_mul_lt_mul_left (hb.trans_lt hn) hε.le

#print axioms absence_of_giant_of_local_decay
#print axioms FiniteGraph.large_component_subset_distant
#print axioms finite_ensemble_markov

end
end Newman
