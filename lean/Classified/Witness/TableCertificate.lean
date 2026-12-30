module

public import Witness.OrderBounds

@[expose] public section

open scoped BigOperators
open Set

namespace HS.AlmostSimple

/-- Efficient divisor enumerator for explicit prime-power certificates.
Computing divisors by searching up to a group order is infeasible for
several of the cited rows. No coprimality assumption is needed. -/
def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorValue fs

def factorDivisors : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p, e) :: fs => ((Finset.range (e+1)).image (p ^ ·)).biUnion
      (fun d => (factorDivisors fs).image (d * ·))

theorem divisors_mul_eq_biUnion {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors = a.divisors.biUnion (fun d => b.divisors.image (d * ·)) := by
  ext n
  rw [Nat.mem_divisors, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn,_⟩
    obtain ⟨d,e,hd,he,heq⟩ := exists_dvd_and_dvd_of_dvd_mul hn
    exact ⟨d,Nat.mem_divisors.mpr ⟨hd,ha⟩, Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨he,hb⟩, heq.symm⟩⟩
  · rintro ⟨d,hd,he⟩
    obtain ⟨e,hmem,heq⟩ := Finset.mem_image.mp he
    rw [← heq]
    exact ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hmem), mul_ne_zero ha hb⟩

theorem factorValue_pos {fs : List (ℕ × ℕ)} (h : ∀ pe ∈ fs, pe.1.Prime) :
    0 < factorValue fs := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    exact Nat.mul_pos (pow_pos (h _ (List.mem_cons_self)).pos e)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem factorDivisors_correct {fs : List (ℕ × ℕ)} (h : ∀ pe ∈ fs, pe.1.Prime) :
    factorDivisors fs = (factorValue fs).divisors := by
  induction fs with
  | nil => simp [factorDivisors, factorValue]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    have hp : p.Prime := h _ List.mem_cons_self
    have hf : ∀ q ∈ fs, q.1.Prime := fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [factorValue, factorDivisors, ih hf, divisors_mul_eq_biUnion (pow_pos hp.pos e).ne'
      (factorValue_pos hf).ne', Nat.divisors_prime_pow hp, Finset.map_eq_image]
    rfl

/-- An upper bound for a divisor sum computed by multiplying the
individual geometric sums. Overlaps are deliberately counted more
than once: the inequality still suffices for the strict row test. -/
def factorSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: fs => (∑ i ∈ Finset.range (e+1), p^i) * factorSigma fs

theorem sum_image_id_le {Y : Type*} (s : Finset Y) (f : Y → ℕ) :
    (s.image f).sum id ≤ s.sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert h]
      exact Nat.add_le_add_left ih _

theorem sum_biUnion_id_le {Y : Type*} (s : Finset Y) (f : Y → Finset ℕ) :
    (s.biUnion f).sum id ≤ ∑ i ∈ s, (f i).sum id := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := id)
    change (f a ∪ s.biUnion f).sum id + (f a ∩ s.biUnion f).sum id = (f a).sum id + (s.biUnion f).sum id at h
    omega

theorem factorDivisors_sum_le (fs : List (ℕ × ℕ)) :
    (factorDivisors fs).sum id ≤ factorSigma fs := by
  induction fs with
  | nil => simp [factorDivisors, factorSigma]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    let D := (Finset.range (e+1)).image (p ^ ·)
    change (D.biUnion (fun d => (factorDivisors fs).image (d * ·))).sum id ≤ _
    calc
      _ ≤ ∑ d ∈ D, ((factorDivisors fs).image (d * ·)).sum id := sum_biUnion_id_le _ _
      _ ≤ ∑ d ∈ D, d * factorSigma fs := by
        apply Finset.sum_le_sum
        intro d _
        refine (sum_image_id_le _ _).trans ?_
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ ih
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (sum_image_id_le (Finset.range (e+1)) (p ^ ·))

theorem sum_toFinset_le_map_sum {Y : Type*} [DecidableEq Y] (xs : List Y) (w : Y → ℕ) :
    xs.toFinset.sum w ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert h]
      exact Nat.add_le_add_left ih _

structure OrderTable where
  label : String
  size : ℕ
  outerMultiple : ℕ
  maximalOrders : List (List (ℕ × ℕ))

namespace OrderTable

def allowed (r : OrderTable) : Finset ℕ := (r.maximalOrders.map factorValue).toFinset

def orderEnvelope (r : OrderTable) : Finset ℕ := r.maximalOrders.toFinset.biUnion factorDivisors

def numerator (r : OrderTable) : ℕ := (r.maximalOrders.map factorSigma).sum

theorem envelope_sum_le (r : OrderTable) : r.orderEnvelope.sum id ≤ r.numerator := by
  refine (sum_biUnion_id_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun fs _ => factorDivisors_sum_le fs)).trans ?_
  exact sum_toFinset_le_map_sum _ _

def score (r : OrderTable) : ℚ :=
  ((r.numerator : ℚ) / (r.size : ℚ)) * quotientMassBound r.outerMultiple

def Check (r : OrderTable) : Prop :=
  (r.maximalOrders.all (fun fs => fs.all (fun pe => decide pe.1.Prime))) = true ∧
  r.outerMultiple ≠ 0 ∧ r.score < 1

instance (r : OrderTable) : Decidable r.Check := by unfold Check; infer_instance

theorem envelope_eq (r : OrderTable) (h : r.Check) :
    r.orderEnvelope = r.allowed.biUnion Nat.divisors := by
  have hp : ∀ fs ∈ r.maximalOrders, ∀ pe ∈ fs, pe.1.Prime := by
    simpa [List.all_eq_true] using h.1
  ext n
  unfold orderEnvelope allowed
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨fs,hfs,hn⟩
    exact ⟨factorValue fs,⟨fs,hfs,rfl⟩,(factorDivisors_correct (hp fs hfs)) ▸ hn⟩
  · rintro ⟨a,⟨fs,hfs,rfl⟩,hn⟩
    exact ⟨fs,hfs,(factorDivisors_correct (hp fs hfs)).symm ▸ hn⟩

/-- Apply a checked numerical row. The socle size, maximal-subgroup
order coverage, quotient order multiple, and quotient repetition remain
explicit mathematical inputs. -/
theorem extension_of_check {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : OrderTable) (h : r.Check) (hSize : Nat.card N = r.size)
    (hMax : ∀ H : Subgroup N, IsCoatom H → Nat.card H ∈ r.allowed)
    (hOut : Nat.card (G ⧸ N) ∣ r.outerMultiple)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G := by
  have hb := kernelMass_le_maximal_order_union (X := N) r.allowed hMax
  rw [← r.envelope_eq h, hSize, ← Nat.cast_sum] at hb
  have hNonneg : 0 ≤ quotientMassBound r.outerMultiple := by
    have hL := divisorSum_le_mul_bound h.2.1 (u := 1) Nat.one_pos
    rw [Nat.cast_one, one_mul] at hL
    exact (Nat.cast_nonneg _ : 0 ≤ divisorSum r.outerMultiple 1).trans hL
  have hu : ((r.orderEnvelope.sum id : ℕ) : ℚ) ≤ r.numerator := by
    exact_mod_cast r.envelope_sum_le
  have hK := hb.trans (div_le_div_of_nonneg_right hu (by positivity))
  exact normal_extension N h.2.1 hOut hQ
    ((mul_le_mul_of_nonneg_right hK hNonneg).trans_lt h.2.2)

end OrderTable

#print axioms factorDivisors_correct
#print axioms factorDivisors_sum_le
#print axioms OrderTable.extension_of_check

end HS.AlmostSimple
