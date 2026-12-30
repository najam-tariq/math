import NT.NetworkScience.DeletionOrdering.MatchingExpectation
import NT.NetworkScience.DeletionOrdering.MatchingFiniteError

open Finset
open scoped Classical BigOperators
namespace Newman
noncomputable section
namespace ColoredTrace

/-- A colored population has a fixed number of owned stubs per vertex
of each type, without requiring fixed vertex counts in those types. -/
structure Layout (A V : Type*) [Fintype A] where
  owner : A→V
  vertexType : V→Type3
  owned_card : ∀ v,(Finset.univ.filter (fun a => owner a=v)).card=degree (vertexType v)

variable {A V : Type*} [Fintype A] (P : Layout A V)

def Layout.owned (v : V) : Finset A := Finset.univ.filter (fun a => P.owner a=v)

def Layout.stubColor (a : A) : Type3 := P.vertexType (P.owner a)

@[simp] lemma mem_owned (v : V) (a : A) : a∈P.owned v ↔ P.owner a=v := by simp [Layout.owned]

lemma Layout.card_owned (v : V) : (P.owned v).card=degree (P.vertexType v) :=
  P.owned_card v

variable [DecidableEq V]

def outgoing (b : A) : Finset (A) := (P.owned (P.owner b)).erase b

lemma outgoing_owner {b c : A} (hc : c ∈ outgoing P b) :
    P.owner c=P.owner b := (mem_owned P _ _).mp (Finset.mem_erase.mp hc).2

lemma outgoing_type {b c : A} (hc : c ∈ outgoing P b) :
    P.stubColor c=P.stubColor b := congrArg P.vertexType (outgoing_owner P hc)

lemma outgoing_card (b : A) : (outgoing P b).card=excess (P.stubColor b) := by
  unfold outgoing
  have hh : (P.owned (P.owner b)).card=degree (P.stubColor b) := P.card_owned _
  rw [Finset.card_erase_of_mem (by simp [Layout.owned]),hh]
  simp [degree]

/-- At level d count the still unqueried continuation stubs reached
after d distinct new vertices. Each trace is weighted by the product
of their independent retention probabilities. The start vertex is
already forbidden and its retention is treated by the caller. -/
def pathMass {M : Pairing.Counts} (p : Match.Full P.stubColor M)
    (s : Type3→ℝ) : ℕ→Finset V→A→ℝ
  | 0, _, _ => 1
  | d+1, visited, a =>
    let b := p.1 a
    if P.owner b ∈ visited then 0 else
      s (P.stubColor b) * ∑ c ∈ outgoing P b, pathMass p s d (insert (P.owner b) visited) c

lemma pathMass_nonneg {M : Pairing.Counts} (p : Match.Full P.stubColor M)
    (s : Type3→ℝ) (h : ∀ i, 0 ≤ s i) (d : ℕ) (visited : Finset V) (a : A) :
    0 ≤ pathMass P p s d visited a := by
  induction d generalizing visited a with
  | zero => exact zero_le_one
  | succ d ih =>
    by_cases hmem : P.owner (p.1 a) ∈ visited
    · simp [pathMass,hmem]
    · simp only [pathMass,hmem,if_false]
      exact mul_nonneg (h _) (Finset.sum_nonneg fun c _ => ih _ _)

def visitedCovers {M : Pairing.Counts} (H : Match.History P.stubColor M)
    (visited : Finset V) : Prop := ∀ x ∈ H.locked, P.owner x ∈ visited

lemma reveal_covers {M : Pairing.Counts} (H : Match.History P.stubColor M)
    (p : H.Completion) {a : A} {visited : Finset V}
    (hvis : visitedCovers P H visited) (ha : P.owner a ∈ visited) :
    visitedCovers P (H.reveal p a) (insert (P.owner (H.perm p a)) visited) := by
  intro x hx
  simp only [Finset.mem_insert]
  rcases (H.mem_reveal_locked p a x).mp hx with rfl | rfl | hx
  · exact Or.inl rfl
  · exact Or.inr ha
  · exact Or.inr (hvis x hx)

lemma outgoing_unlocked_reveal {M : Pairing.Counts} (H : Match.History P.stubColor M)
    (p : H.Completion) {a c : A} {visited : Finset V}
    (hvis : visitedCovers P H visited) (ha : P.owner a ∈ visited)
    (hb : P.owner (H.perm p a) ∉ visited) (hc : c ∈ outgoing P (H.perm p a)) :
    c ∉ (H.reveal p a).locked := by
  intro hh
  have he := outgoing_owner P hc
  rcases (H.mem_reveal_locked p a c).mp hh with h | rfl | h
  · exact (Finset.mem_erase.mp hc).1 h
  · exact hb (he ▸ ha)
  · exact hb (he ▸ hvis c h)

lemma outgoing_active {b c : A} (hc : c ∈ outgoing P b) :
    excess (P.stubColor c) ≠ 0 := by
  rw [outgoing_type P hc,← outgoing_card P b]
  exact (Finset.card_pos.mpr ⟨c,hc⟩).ne'

/-- Subcritical comparison on the actual finite matching space.
The only branching input is a row bound for the initial history and
all possible histories with enough exposures remaining. -/
theorem path_mass_comparison {M : Pairing.Counts}
    (s : Type3→ℝ) (hs : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ) (B : ℕ)
    (hrow : ∀ (H : Match.History P.stubColor M) (a : A),
      H.locked.card ≤ B → a ∉ H.locked → excess (P.stubColor a) ≠ 0 →
      (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
         (s j*(excess j:ℝ))) ≤ ρ) :
    ∀ d (H : Match.History P.stubColor M) (visited : Finset V) (a : A),
      H.locked.card+2*d ≤ B → a ∉ H.locked → P.owner a ∈ visited → visitedCovers P H visited →
      H.expectation (fun q => pathMass P q s d visited a) ≤
        if excess (P.stubColor a)=0 then (if d=0 then 1 else 4*ρ^(d-1)) else ρ^d := by
  intro d
  induction d with
  | zero =>
    intro H visited a _ _ _ _
    simp only [pow_zero,if_true,ite_self]
    exact (H.expectation_const 1).le
  | succ d ih =>
    intro H visited a hB ha hva hvis
    let f (q : Match.Full P.stubColor M) := pathMass P q s (d+1) visited a
    let weight (j : Type3) := s j*(excess j:ℝ)
    have hstep (p : H.Completion) :
        (H.reveal p a).expectation f ≤ weight (P.stubColor (H.perm p a))*ρ^d := by
      let R := H.reveal p a
      let b := H.perm p a
      have hba : a ∈ R.locked := (H.mem_reveal_locked p a a).mpr (Or.inr (Or.inl rfl))
      have he (q : R.Completion) : q.1.1 a=b := R.agrees q hba
      by_cases hb : P.owner b ∈ visited
      · have hz (q : R.Completion) : f q.1=0 := by
          simp only [f,pathMass,he q,hb,if_true]
        have hle := R.expectation_le f (fun _ => 0) (fun q => (hz q).le)
        rw [R.expectation_const] at hle
        exact hle.trans (mul_nonneg (mul_nonneg (hs _) (Nat.cast_nonneg _)) (pow_nonneg hρ _))
      · let g (q : Match.Full P.stubColor M) :=
          s (P.stubColor b) * ∑ c ∈ outgoing P b, pathMass P q s d (insert (P.owner b) visited) c
        have hle : R.expectation f ≤ R.expectation g :=
          R.expectation_le f g (fun q => by
            simp only [f,g,pathMass,he q,hb,if_false,le_refl])
        refine hle.trans ?_
        unfold g
        rw [R.expectation_mul_const,R.expectation_sum]
        have hsubs (c : A) (hc : c ∈ outgoing P b) :
            R.expectation (fun q => pathMass P q s d (insert (P.owner b) visited) c) ≤ ρ^d := by
          have hR : R.locked.card ≤ H.locked.card+2 := H.reveal_lock_growth p a
          have hRb : R.locked.card+2*d ≤ B := by omega
          have hRc : P.owner c ∈ insert (P.owner b) visited := by
            rw [outgoing_owner P hc]
            exact mem_insert_self _ _
          have hrec := ih R (insert (P.owner b) visited) c hRb
            (outgoing_unlocked_reveal P H p hvis hva hb hc) hRc (reveal_covers P H p hvis hva)
          simpa only [if_neg (outgoing_active P hc)] using hrec
        calc
          _ ≤ s (P.stubColor b)*(∑ _c ∈ outgoing P b, ρ^d) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsubs) (hs _)
          _ = _ := by
            rw [Finset.sum_const,nsmul_eq_mul,outgoing_card,mul_assoc]
    calc
      H.expectation f ≤ ∑ b : A, H.pairProbability a b * (weight (P.stubColor b)*ρ^d) :=
        H.expectation_le_of_revealed_bounds a f _ hstep
      _ = (∑ b : A, H.pairProbability a b * weight (P.stubColor b))*ρ^d := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ ≤ _ := by
        by_cases hi : excess (P.stubColor a)=0
        · simp only [hi,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
          have hw (b : A) : weight (P.stubColor b) ≤ 4 := by
            have hx : ∀ j : Type3, (excess j:ℝ) ≤ 4 := by
              intro j
              fin_cases j <;> norm_num [excess]
            exact (mul_le_mul_of_nonneg_right (hs₁ _) (Nat.cast_nonneg _)).trans
              (by simpa only [one_mul] using hx (P.stubColor b))
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
          calc
            _ ≤ ∑ b : A, H.pairProbability a b*4 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hw b) (H.pairProbability_nonneg a b)
            _ = 4 := by rw [← Finset.sum_mul,H.pairProbability_sum_one,one_mul]
        · rw [if_neg hi,H.pairProbability_sum_type a weight,pow_succ,mul_comm (ρ^d) ρ]
          exact mul_le_mul_of_nonneg_right (hrow H a (by omega) ha hi) (pow_nonneg hρ _)

#print axioms path_mass_comparison

end ColoredTrace
end
end Newman
