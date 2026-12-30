import NT.NetworkScience.DeletionOrdering.MatchingExpectation
import NT.NetworkScience.DeletionOrdering.InternalMatching

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace OneType

open Match

variable {A V : Type*} [Fintype A] [Fintype V]

def color (_ : A) : Unit := ()
def table [Fintype A] (_ _ : Unit) : ℕ := Fintype.card A

abbrev Pairing (A : Type*) [Fintype A] := Full (color (A := A)) (table (A := A))
abbrev History (A : Type*) [Fintype A] := Match.History (color (A := A)) (table (A := A))

lemma valid_of_bare (p : Bare A) : Valid color (table (A := A)) p.1 :=
  ⟨p.2.involutive,p.2.noFixed,fun i j => by
    cases i
    cases j
    simp [incidence,color,table]⟩

def bareEquiv : Bare A ≃ Pairing A where
  toFun p := ⟨p.1,valid_of_bare p⟩
  invFun p := ⟨p.1,p.2.involutive,p.2.noFixed⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ownerStubs (owner : A→V) (v : V) : Finset A :=
  Finset.univ.filter (fun a => owner a=v)
def degree (owner : A→V) (v : V) : ℕ := (ownerStubs owner v).card

def seenStubs (owner : A→V) (seen : Finset V) : Finset A :=
  Finset.univ.filter (fun a => owner a∈seen)

def active (owner : A→V) (H : History A) (seen : Finset V) : Finset A :=
  seenStubs owner seen \ H.locked

def covers (owner : A→V) (H : History A) (seen : Finset V) : Prop :=
  H.locked ⊆ seenStubs owner seen

lemma covers_reveal (owner : A→V) (H : History A) (seen : Finset V)
    (p : H.Completion) {a : A} (h : covers owner H seen) (ha : owner a∈seen) :
    covers owner (H.reveal p a) (insert (owner (H.perm p a)) seen) := by
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases (H.mem_reveal_locked p a x).mp hx with rfl | rfl | hx
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem ha
  · exact mem_insert_of_mem (Finset.mem_filter.mp (h hx)).2

lemma reveal_card (H : History A) (p : H.Completion) {a : A} (ha : a∉H.locked) :
    (H.reveal p a).locked.card=H.locked.card+2 := by
  have hb := H.partner_unlocked p ha
  have hn := (H.valid p).noFixed a
  change (insert (H.perm p a) (insert a H.locked)).card=H.locked.card+2
  have hc : H.perm p a∉insert a H.locked := fun hc =>
    (Finset.mem_insert.mp hc).elim hn hb
  rw [Finset.card_insert_of_notMem hc,Finset.card_insert_of_notMem ha]

lemma seenStubs_insert_card (owner : A→V) (seen : Finset V) (v : V) :
    (seenStubs owner (insert v seen)).card =
      (seenStubs owner seen).card+(if v∈seen then 0 else degree owner v) := by
  by_cases hv : v∈seen
  · simp [hv,Finset.insert_eq_of_mem]
  · have he : seenStubs owner (insert v seen) = (seenStubs owner seen)∪ownerStubs owner v := by
      ext a
      simp [seenStubs,ownerStubs,or_comm]
    have hd : Disjoint (seenStubs owner seen) (ownerStubs owner v) := by
      apply Finset.disjoint_left.mpr
      intro a hs hd
      exact hv ((Finset.mem_filter.mp hd).2 ▸ (Finset.mem_filter.mp hs).2)
    simp [hv,he,Finset.card_union_of_disjoint hd,degree]

lemma active_card_real (owner : A→V) (H : History A) (seen : Finset V)
    (h : covers owner H seen) :
    ((active owner H seen).card:ℝ)=((seenStubs owner seen).card:ℝ)-H.locked.card := by
  unfold active
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]

def discoveredWeight (owner : A→V) (seen : Finset V) (b : A) : ℝ :=
  if owner b∈seen then 0 else degree owner (owner b)

/-- Binding an active stub changes the frontier by d-2 if its partner
belongs to a new degree-d vertex, and by -2 on a collision. -/
theorem frontier_increment (owner : A→V) (H : History A) (seen : Finset V)
    (p : H.Completion) {a : A} (h : covers owner H seen) (ha : a∈active owner H seen) :
    ((active owner (H.reveal p a) (insert (owner (H.perm p a)) seen)).card:ℝ) -
      (active owner H seen).card = discoveredWeight owner seen (H.perm p a)-2 := by
  have hc := covers_reveal owner H seen p h
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  rw [active_card_real _ _ _ hc,active_card_real _ _ _ h,
    reveal_card H p (Finset.mem_sdiff.mp ha).2,seenStubs_insert_card,Nat.cast_add,Nat.cast_add]
  unfold discoveredWeight
  split_ifs <;> push_cast <;> ring

lemma single_type_probability (H : History A) {a : A} (ha : a∉H.locked) (b : A) :
    H.pairProbability a b =
      if b∈H.candidates a () then 1/((H.candidates a ()).card:ℝ) else 0 := by
  have he : H.classCompletions a ()=Finset.univ := by ext p; simp [Match.History.classCompletions,color]
  by_cases hb : b∈H.candidates a ()
  · rw [if_pos hb]
    have hn : (H.classCompletions a ()).Nonempty := he.symm ▸ Finset.univ_nonempty
    have hh := H.uniform_candidate_probability ha hb hn
    rw [he,Finset.card_univ] at hh
    exact hh
  · rw [if_neg hb]
    have hd : H.pairCompletions a b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpa : H.perm p a=b := (Finset.mem_filter.mp hp).2
      apply hb
      rw [← hpa]
      exact (H.perm_mem_candidates p ha).mpr rfl
    simp [Match.History.pairProbability,hd]

/-- Exact expected newly activated stub count at an active query.
All stubs of a still unseen vertex are available, so the numerator
can be written as a sum over the original full stub population. -/
theorem expected_discovery (owner : A→V) (H : History A) (seen : Finset V)
    {a : A} (h : covers owner H seen) (ha : a∈active owner H seen) :
    (∑ b : A, H.pairProbability a b*discoveredWeight owner seen b) =
      (∑ b : A, discoveredWeight owner seen b)/(H.candidates a ()).card := by
  have hfree := (Finset.mem_sdiff.mp ha).2
  have has : owner a∈seen := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  calc
    _ = ∑ b : A, (1/((H.candidates a ()).card:ℝ))*discoveredWeight owner seen b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [single_type_probability H hfree b]
      by_cases hb : b∈H.candidates a ()
      · rw [if_pos hb]
      · have hv : owner b∈seen := by
          by_contra hn
          apply hb
          have hbl : b∉H.locked := fun hh => hn (Finset.mem_filter.mp (h hh)).2
          have hba : b≠a := fun he => hn (he.symm ▸ has)
          exact Finset.mem_erase.mpr ⟨hba,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbl,rfl⟩⟩
        simp [hb,discoveredWeight,hv]
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma seen_loss_bound (owner : A→V) (seen : Finset V) (D : ℕ)
    (hD : ∀ v, degree owner v≤D) :
    (∑ a : A, if owner a∈seen then (degree owner (owner a):ℝ) else 0) ≤
      (seen.card:ℝ)*(D:ℝ)^2 := by
  rw [← Finset.sum_filter]
  have he := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset A) seen owner
    (fun a => (degree owner (owner a):ℝ))
  rw [← he]
  calc
    _ ≤ ∑ _v∈seen, (D:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro v _
      have hv : (∑ a∈Finset.univ.filter (fun a => owner a=v), (degree owner (owner a):ℝ)) =
          ∑ _a∈ownerStubs owner v, (degree owner v:ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      rw [hv,Finset.sum_const,nsmul_eq_mul]
      change (degree owner v:ℝ)*(degree owner v:ℝ)≤(D:ℝ)^2
      rw [← pow_two]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hD v)) 2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma discovery_lower (owner : A→V) (seen : Finset V) (D : ℕ)
    (hD : ∀ v, degree owner v≤D) :
    (∑ a : A, (degree owner (owner a):ℝ))-(seen.card:ℝ)*(D:ℝ)^2 ≤
      ∑ a : A, discoveredWeight owner seen a := by
  have hsum : (∑ a : A, discoveredWeight owner seen a) +
      (∑ a : A, if owner a∈seen then (degree owner (owner a):ℝ) else 0) =
      ∑ a : A, (degree owner (owner a):ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [discoveredWeight]
    split_ifs <;> simp
  linarith only [hsum,seen_loss_bound owner seen D hD]

/-- Positive finite exploration drift in a uniform one-type matching.
The moment is stated in size-biased stub form. The bound holds at
every feasible exposed history with only a small seen population. -/
theorem positive_frontier_drift (owner : A→V) (H : History A) (seen : Finset V)
    {a : A} (h : covers owner H seen) (ha : a∈active owner H seen)
    (D : ℕ) (hD : ∀ v, degree owner v≤D) (η : ℝ) (hη : 0<η)
    (hm : (2+η)*(Fintype.card A:ℝ) ≤ ∑ a : A, (degree owner (owner a):ℝ))
    (hsize : (seen.card:ℝ)*(D:ℝ)^2 ≤ (η/2)*(Fintype.card A:ℝ)) :
    η/2 ≤ ∑ b : A, H.pairProbability a b*(discoveredWeight owner seen b-2) := by
  have hden : 0<((H.candidates a ()).card:ℝ) := by
    let p : H.Completion := Classical.choice inferInstance
    have hf := (Finset.mem_sdiff.mp ha).2
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨H.perm p a,(H.perm_mem_candidates p hf).mpr rfl⟩)
  have hden' : ((H.candidates a ()).card:ℝ)≤Fintype.card A :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  have hl : (2+η/2)*(Fintype.card A:ℝ) ≤ ∑ a : A, discoveredWeight owner seen a := by
    linarith only [hm,hsize,discovery_lower owner seen D hD]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [expected_discovery owner H seen h ha,← Finset.sum_mul,H.pairProbability_sum_one,one_mul]
  suffices hh : 2+η/2 ≤ (∑ a : A, discoveredWeight owner seen a)/(H.candidates a ()).card by
    linarith only [hh]
  apply (le_div_iff₀ hden).2
  exact (mul_le_mul_of_nonneg_left hden' (by linarith)).trans hl

#print axioms frontier_increment
#print axioms positive_frontier_drift

end OneType
end
end Newman
