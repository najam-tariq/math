import NT.NetworkScience.DeletionOrdering.MatchingExpectation
import NT.NetworkScience.DeletionOrdering.MatchingFiniteError

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Pairing

def outgoing {n : ℕ} (b : Stub n) : Finset (Stub n) := (owned (owner b)).erase b

lemma outgoing_owner {n : ℕ} {b c : Stub n} (hc : c ∈ outgoing b) :
    owner c=owner b := (Finset.mem_filter.mp (Finset.mem_erase.mp hc).2).2

lemma outgoing_type {n : ℕ} {b c : Stub n} (hc : c ∈ outgoing b) :
    stubColor c=stubColor b := congrArg (fun v : Vertex n => v.1) (outgoing_owner hc)

lemma outgoing_card {n : ℕ} (b : Stub n) : (outgoing b).card=excess (stubColor b) := by
  unfold outgoing
  rw [Finset.card_erase_of_mem (by simp [owned]),owned_card]
  simp [owner,stubColor,degree]

/-- At level d count the still unqueried continuation stubs reached
after d distinct new vertices. Each trace is weighted by the product
of their independent retention probabilities. The start vertex is
already forbidden and its retention is treated by the caller. -/
def pathMass {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→ℝ) : ℕ→Finset (Vertex n)→Stub n→ℝ
  | 0, _, _ => 1
  | d+1, visited, a =>
    let b := p.1 a
    if owner b ∈ visited then 0 else
      s (stubColor b) * ∑ c ∈ outgoing b, pathMass p s d (insert (owner b) visited) c

lemma pathMass_nonneg {n : ℕ} {M : Counts} (p : Match.Full (stubColor (n := n)) M)
    (s : Type3→ℝ) (h : ∀ i, 0 ≤ s i) (d : ℕ) (visited : Finset (Vertex n)) (a : Stub n) :
    0 ≤ pathMass p s d visited a := by
  induction d generalizing visited a with
  | zero => exact zero_le_one
  | succ d ih =>
    by_cases hmem : owner (p.1 a) ∈ visited
    · simp [pathMass,hmem]
    · simp only [pathMass,hmem,if_false]
      exact mul_nonneg (h _) (Finset.sum_nonneg fun c _ => ih _ _)

def visitedCovers {n : ℕ} {M : Counts} (H : Match.History (stubColor (n := n)) M)
    (visited : Finset (Vertex n)) : Prop := ∀ x ∈ H.locked, owner x ∈ visited

lemma reveal_covers {n : ℕ} {M : Counts} (H : Match.History (stubColor (n := n)) M)
    (p : H.Completion) {a : Stub n} {visited : Finset (Vertex n)}
    (hvis : visitedCovers H visited) (ha : owner a ∈ visited) :
    visitedCovers (H.reveal p a) (insert (owner (H.perm p a)) visited) := by
  intro x hx
  simp only [Finset.mem_insert]
  rcases (H.mem_reveal_locked p a x).mp hx with rfl | rfl | hx
  · exact Or.inl rfl
  · exact Or.inr ha
  · exact Or.inr (hvis x hx)

lemma outgoing_unlocked_reveal {n : ℕ} {M : Counts} (H : Match.History (stubColor (n := n)) M)
    (p : H.Completion) {a c : Stub n} {visited : Finset (Vertex n)}
    (hvis : visitedCovers H visited) (ha : owner a ∈ visited)
    (hb : owner (H.perm p a) ∉ visited) (hc : c ∈ outgoing (H.perm p a)) :
    c ∉ (H.reveal p a).locked := by
  intro hh
  have he := outgoing_owner hc
  rcases (H.mem_reveal_locked p a c).mp hh with h | rfl | h
  · exact (Finset.mem_erase.mp hc).1 h
  · exact hb (he ▸ ha)
  · exact hb (he ▸ hvis c h)

lemma outgoing_active {n : ℕ} {b c : Stub n} (hc : c ∈ outgoing b) :
    excess (stubColor c) ≠ 0 := by
  rw [outgoing_type hc,← outgoing_card b]
  exact (Finset.card_pos.mpr ⟨c,hc⟩).ne'

/-- Subcritical comparison on the actual finite matching space.
The only branching input is a row bound for the initial history and
all possible histories with enough exposures remaining. -/
theorem path_mass_comparison {n : ℕ} {M : Counts}
    (s : Type3→ℝ) (hs : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1) (ρ : ℝ) (hρ : 0 ≤ ρ) (B : ℕ)
    (hrow : ∀ (H : Match.History (stubColor (n := n)) M) (a : Stub n),
      H.locked.card ≤ B → a ∉ H.locked → excess (stubColor a) ≠ 0 →
      (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
         (s j*(excess j:ℝ))) ≤ ρ) :
    ∀ d (H : Match.History (stubColor (n := n)) M) (visited : Finset (Vertex n)) (a : Stub n),
      H.locked.card+2*d ≤ B → a ∉ H.locked → owner a ∈ visited → visitedCovers H visited →
      H.expectation (fun q => pathMass q s d visited a) ≤
        if excess (stubColor a)=0 then (if d=0 then 1 else 4*ρ^(d-1)) else ρ^d := by
  intro d
  induction d with
  | zero =>
    intro H visited a _ _ _ _
    simp only [pow_zero,if_true,ite_self]
    exact (H.expectation_const 1).le
  | succ d ih =>
    intro H visited a hB ha hva hvis
    let f (q : Match.Full (stubColor (n := n)) M) := pathMass q s (d+1) visited a
    let weight (j : Type3) := s j*(excess j:ℝ)
    have hstep (p : H.Completion) :
        (H.reveal p a).expectation f ≤ weight (stubColor (H.perm p a))*ρ^d := by
      let R := H.reveal p a
      let b := H.perm p a
      have hba : a ∈ R.locked := (H.mem_reveal_locked p a a).mpr (Or.inr (Or.inl rfl))
      have he (q : R.Completion) : q.1.1 a=b := R.agrees q hba
      by_cases hb : owner b ∈ visited
      · have hz (q : R.Completion) : f q.1=0 := by
          simp only [f,pathMass,he q,hb,if_true]
        have hle := R.expectation_le f (fun _ => 0) (fun q => (hz q).le)
        rw [R.expectation_const] at hle
        exact hle.trans (mul_nonneg (mul_nonneg (hs _) (Nat.cast_nonneg _)) (pow_nonneg hρ _))
      · let g (q : Match.Full (stubColor (n := n)) M) :=
          s (stubColor b) * ∑ c ∈ outgoing b, pathMass q s d (insert (owner b) visited) c
        have hle : R.expectation f ≤ R.expectation g :=
          R.expectation_le f g (fun q => by
            simp only [f,g,pathMass,he q,hb,if_false,le_refl])
        refine hle.trans ?_
        unfold g
        rw [R.expectation_mul_const,R.expectation_sum]
        have hsubs (c : Stub n) (hc : c ∈ outgoing b) :
            R.expectation (fun q => pathMass q s d (insert (owner b) visited) c) ≤ ρ^d := by
          have hR : R.locked.card ≤ H.locked.card+2 := H.reveal_lock_growth p a
          have hRb : R.locked.card+2*d ≤ B := by omega
          have hRc : owner c ∈ insert (owner b) visited := by
            rw [outgoing_owner hc]
            exact mem_insert_self _ _
          have hrec := ih R (insert (owner b) visited) c hRb
            (outgoing_unlocked_reveal H p hvis hva hb hc) hRc (reveal_covers H p hvis hva)
          simpa only [if_neg (outgoing_active hc)] using hrec
        calc
          _ ≤ s (stubColor b)*(∑ _c ∈ outgoing b, ρ^d) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsubs) (hs _)
          _ = _ := by
            rw [Finset.sum_const,nsmul_eq_mul,outgoing_card,mul_assoc]
    calc
      H.expectation f ≤ ∑ b : Stub n, H.pairProbability a b * (weight (stubColor b)*ρ^d) :=
        H.expectation_le_of_revealed_bounds a f _ hstep
      _ = (∑ b : Stub n, H.pairProbability a b * weight (stubColor b))*ρ^d := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ ≤ _ := by
        by_cases hi : excess (stubColor a)=0
        · simp only [hi,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
          have hw (b : Stub n) : weight (stubColor b) ≤ 4 := by
            have hx : ∀ j : Type3, (excess j:ℝ) ≤ 4 := by
              intro j
              fin_cases j <;> norm_num [excess]
            exact (mul_le_mul_of_nonneg_right (hs₁ _) (Nat.cast_nonneg _)).trans
              (by simpa only [one_mul] using hx (stubColor b))
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
          calc
            _ ≤ ∑ b : Stub n, H.pairProbability a b*4 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hw b) (H.pairProbability_nonneg a b)
            _ = 4 := by rw [← Finset.sum_mul,H.pairProbability_sum_one,one_mul]
        · rw [if_neg hi,H.pairProbability_sum_type a weight,pow_succ,mul_comm (ρ^d) ρ]
          exact mul_le_mul_of_nonneg_right (hrow H a (by omega) ha hi) (pow_nonneg hρ _)

/-- The geometric rate on a continuing source type. -/
theorem path_mass_subcritical {n : ℕ} {M : Counts}
    (s : Type3→ℝ) (hs : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (B : ℕ)
    (hrow : ∀ (H : Match.History (stubColor (n := n)) M) (a : Stub n),
      H.locked.card ≤ B → a ∉ H.locked → excess (stubColor a) ≠ 0 →
      (∑ j : Type3, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*
         (s j*(excess j:ℝ))) ≤ ρ)
    (d : ℕ) (H : Match.History (stubColor (n := n)) M)
    (visited : Finset (Vertex n)) (a : Stub n)
    (hB : H.locked.card+2*d ≤ B) (ha : a ∉ H.locked) (hstart : owner a ∈ visited)
    (hvis : visitedCovers H visited) (hi : excess (stubColor a) ≠ 0) :
    H.expectation (fun q => pathMass q s d visited a) ≤ ρ^d := by
  simpa only [if_neg hi] using path_mass_comparison s hs hs₁ ρ hρ B hrow d H visited a hB ha hstart hvis

#print axioms path_mass_comparison
#print axioms path_mass_subcritical

end Pairing
end
end Newman
