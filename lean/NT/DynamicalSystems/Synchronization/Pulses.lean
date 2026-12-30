import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Mirollo

open Finset
noncomputable section
abbrev V := Fin 14
abbrev Voltages := V → ℝ

def α : ℝ := 117/10
def β : ℝ := 3/5
def inputI : ℝ := 117/107
def pulse : ℝ := 6/107

theorem α_const : α=inputI/(inputI-1) := by norm_num [α,inputI]
theorem β_const : β=pulse/(inputI-1) := by norm_num [β,pulse,inputI]
theorem β_nonneg : 0≤β := by norm_num [β]

def hub : V := 13
def leader : V := 0
def aClique : Finset V := univ.filter (fun i : V => i.val < 9)
def bClique : Finset V := univ.filter (fun i : V => 9 ≤ i.val ∧ i.val < 13)
def hubSet : Finset V := {hub}
def aHub : Finset V := aClique ∪ hubSet

def adjacent (i j : V) : Bool :=
  decide (i≠j ∧ (i=hub ∨ j=hub ∨ (i∈aClique ∧ j∈aClique) ∨ (i∈bClique ∧ j∈bClique)))

def graph : SimpleGraph V where
  Adj i j := adjacent i j=true
  symm := by
    intro i j
    simp only [adjacent,decide_eq_true_eq]
    tauto
  loopless := ⟨fun i => by simp [adjacent]⟩

theorem hub_adj {i : V} (h : i≠hub) : graph.Adj i hub := by
  change adjacent i hub=true
  simp [adjacent,h]

theorem graph_connected : graph.Connected := by
  constructor
  · intro i j
    have H (v : V) : graph.Reachable v hub := by
      by_cases hv : v=hub
      · subst v
        exact SimpleGraph.Reachable.refl _
      · exact (hub_adj hv).reachable
    exact (H i).trans (H j).symm

def received (S : Finset V) (i : V) : ℕ :=
  (S.filter fun j => adjacent i j).card

theorem received_mono {S T : Finset V} (h : S⊆T) (i : V) :
    received S i≤received T i :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem receiving_b :
    ∀ i : V, received bClique i=if i∈aClique then 0 else if i=hub then 4 else 3 := by decide +kernel
theorem receiving_hub :
    ∀ i : V, received hubSet i=if i=hub then 0 else 1 := by decide +kernel
theorem receiving_ahub :
    ∀ i : V, received aHub i=if i=hub then 9 else if i∈aClique then 9 else 1 := by decide +kernel
theorem receiving_a :
    ∀ i : V, received aClique i=if i=hub then 9 else if i∈aClique then 8 else 0 := by decide +kernel
theorem receiving_leader :
    ∀ i : V, received {leader} i=if i∈aClique ∧ i≠leader ∨ i=hub then 1 else 0 := by decide +kernel
theorem receiving_b_leader :
    ∀ i j : V, j∈bClique → i∈bClique → i≠j → received {j} i=1 := by decide +kernel
theorem group_cover : ∀ i : V, i∈aClique ∨ i∈bClique ∨ i=hub := by decide
theorem aHub_not_b : ∀ i : V, i∈aHub ↔ i∉bClique := by decide
theorem b_nonempty : bClique.Nonempty := ⟨9,by decide⟩

/-- One round of the immediate induced-firing closure in timer coordinates. -/
def grow (t : Voltages) (q : ℝ) (S : Finset V) : Finset V :=
  S ∪ (univ.filter fun i => t i ≤ q+β*q*(received S i:ℝ))

theorem grow_mem {t : Voltages} {q : ℝ} {S : Finset V} {i : V} :
    i∈grow t q S ↔ i∈S ∨ t i≤q+β*q*(received S i:ℝ) := by simp [grow]

theorem grow_mono (t : Voltages) {q : ℝ} (hq : 0≤q) : Monotone (grow t q) := by
  intro S T hST i hi
  apply grow_mem.mpr
  rcases grow_mem.mp hi with h | h
  · exact Or.inl (hST h)
  · have hm : (received S i:ℝ)≤(received T i:ℝ) := by exact_mod_cast received_mono hST i
    have hβq := mul_nonneg β_nonneg hq
    exact Or.inr (h.trans (by gcongr))

theorem grow_extensive (t : Voltages) (q : ℝ) (S : Finset V) : S⊆grow t q S :=
  fun _ h => grow_mem.mpr (Or.inl h)

def rounds (t : Voltages) (q : ℝ) (k : ℕ) : Finset V :=
  (grow t q)^[k] ∅

def fires (t : Voltages) (q : ℝ) : Finset V := rounds t q 14

theorem rounds_succ (t : Voltages) (q : ℝ) (k : ℕ) :
    rounds t q (k+1)=grow t q (rounds t q k) := by
  simp [rounds,Function.iterate_succ_apply']

theorem rounds_monotone (t : Voltages) (q : ℝ) : Monotone (rounds t q) :=
  monotone_nat_of_le_succ fun k => by
    rw [rounds_succ]
    exact grow_extensive _ _ _

/-- A closed firing set reached by the indicated round is exactly the
full cascade, with no reliance on a tie-breaking convention. -/
theorem fire_exact (t : Voltages) {q : ℝ} (hq : 0≤q) (S : Finset V) {k : ℕ}
    (hk : k≤14) (hS : S⊆rounds t q k)
    (closed : ∀ i∉S, q+β*q*(received S i:ℝ)<t i) :
    fires t q=S := by
  have hc : grow t q S⊆S := by
    intro i hi
    rcases grow_mem.mp hi with h | h
    · exact h
    · by_contra hn
      exact (not_lt_of_ge h) (closed i hn)
  have hround : ∀ n, rounds t q n ⊆ S := by
    intro n
    induction n with
    | zero => simp [rounds]
    | succ n ih =>
      rw [rounds_succ]
      exact (grow_mono t hq ih).trans hc
  exact le_antisymm (hround 14) (hS.trans (rounds_monotone t q hk))

/-- A firing resets the timer to αq; a surviving oscillator keeps all pulses. -/
def post (t : Voltages) (q : ℝ) (S : Finset V) : Voltages :=
  fun i => if i∈S then α*q else t i-β*q*(received S i:ℝ)

structure Event (clock : ℝ) (t : Voltages) (q : ℝ) (S : Finset V) (t' : Voltages) : Prop where
  tpos : clock<q
  next : ∀ i, q≤t i
  natural : ∃ i, t i=q
  closure : fires t q=S
  reset : post t q S=t'

#print axioms graph_connected
#print axioms fire_exact

end
end Mirollo
