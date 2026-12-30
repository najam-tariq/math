module

public import Witness.TableCertificate

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple

/-- Every divisor that passes the full product cutoff comes from a pair that
passes the relaxed cutoff based on a lower endpoint for the left divisor. -/
theorem divisorTail_le_split (a b m : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (low : ℕ → ℕ) (hLow : ∀ d ∈ a.divisors, low d ≤ d) :
    ((a*b).divisors.filter (fun z => z*m ≤ a*b)).sum id ≤
      ∑ d ∈ a.divisors, d * ((b.divisors.filter (fun e => low d * e * m ≤ a*b)).sum id) := by
  classical
  let cover (d : ℕ) :=
    (b.divisors.filter (fun e => low d * e * m ≤ a*b)).image (d * ·)
  have hs : (a*b).divisors.filter (fun z => z*m ≤ a*b) ⊆ a.divisors.biUnion cover := by
    intro z hz
    obtain ⟨hz,hcut⟩ := Finset.mem_filter.mp hz
    rw [divisors_mul_eq_biUnion ha hb] at hz
    obtain ⟨d,hd,hde⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hde
    have hc := Nat.mul_le_mul_right m (Nat.mul_le_mul_right e (hLow d hd))
    exact Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he,hc.trans hcut⟩,rfl⟩⟩
  calc
    _ ≤ (a.divisors.biUnion cover).sum id := Finset.sum_le_sum_of_subset hs
    _ ≤ ∑ d ∈ a.divisors, (cover d).sum id := sum_biUnion_id_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.mul_sum]
      exact sum_image_id_le _ _

/-- Aggregate equal lower endpoints before searching the right block. This
avoids building or scanning the full set of divisors. -/
theorem divisorTail_le_buckets (a b m : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (low : ℕ → ℕ) (hLow : ∀ d ∈ a.divisors, low d ≤ d) :
    ((a*b).divisors.filter (fun z => z*m ≤ a*b)).sum id ≤
      ∑ k ∈ a.divisors.image low,
        ((a.divisors.filter (fun d => low d = k)).sum id) *
          ((b.divisors.filter (fun e => k*e*m ≤ a*b)).sum id) := by
  refine (divisorTail_le_split a b m ha hb low hLow).trans ?_
  let w (k : ℕ) := (b.divisors.filter (fun e => k*e*m ≤ a*b)).sum id
  change (∑ d ∈ a.divisors, d * w (low d)) ≤
    ∑ k ∈ a.divisors.image low, ((a.divisors.filter (fun d => low d = k)).sum id) * w k
  apply le_of_eq
  rw [← Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem low hd)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(Finset.mem_filter.mp hd).2]
  rfl

def bucketLow (half : Bool) (d : ℕ) : ℕ :=
  let width := 2 ^ (d.log2 - if half then 1 else 0)
  d / width * width

theorem bucketLow_le (half : Bool) (d : ℕ) : bucketLow half d ≤ d :=
  Nat.div_mul_le_self _ _

structure BucketRow where
  label : String
  minIndex : ℕ
  outer : ℕ
  size : ℕ
  leftFactors : List (ℕ × ℕ)
  rightFactors : List (ℕ × ℕ)
  half : Bool

namespace BucketRow

def numerator (r : BucketRow) : ℕ :=
  let A := factorDivisors r.leftFactors
  let B := factorDivisors r.rightFactors
  let low := bucketLow r.half
  ∑ k ∈ A.image low, ((A.filter (fun d => low d = k)).sum id) *
    ((B.filter (fun e => k * e * r.minIndex ≤ r.size)).sum id)

theorem tail_le (r : BucketRow)
    (hA : ∀ pe ∈ r.leftFactors, pe.1.Prime)
    (hB : ∀ pe ∈ r.rightFactors, pe.1.Prime)
    (hSize : factorValue r.leftFactors * factorValue r.rightFactors = r.size) :
    (r.size.divisors.filter (fun z => z * r.minIndex ≤ r.size)).sum id ≤ r.numerator := by
  have h := divisorTail_le_buckets _ _ r.minIndex (factorValue_pos hA).ne'
      (factorValue_pos hB).ne' (bucketLow r.half) (fun d _ => bucketLow_le r.half d)
  rw [← factorDivisors_correct hA, ← factorDivisors_correct hB, hSize] at h
  exact h

theorem extension_of_check {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : BucketRow)
    (hA : ∀ pe ∈ r.leftFactors, pe.1.Prime)
    (hB : ∀ pe ∈ r.rightFactors, pe.1.Prime)
    (hSize : factorValue r.leftFactors * factorValue r.rightFactors = r.size)
    (ht : r.outer ≠ 0) (ht0 : 0 ≤ quotientMassBound r.outer)
    (hScore : (r.numerator : ℚ) * quotientMassBound r.outer < r.size)
    (hCard : Nat.card N = r.size)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.minIndex ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ r.outer)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G := by
  have h := kernelMass_le_divisor_tail (X := N) r.minIndex hm
  rw [hCard, ← Nat.cast_sum] at h
  have h' : (((r.size.divisors.filter (fun z => z * r.minIndex ≤ r.size)).sum id : ℕ) : ℚ) ≤
      r.numerator := by exact_mod_cast r.tail_le hA hB hSize
  have hsize : (0 : ℚ) < r.size := by exact_mod_cast (hCard ▸ (Nat.card_pos (α := N)))
  have h'' := h.trans (div_le_div_of_nonneg_right h' hsize.le)
  apply normal_extension N ht hDiv hQ
  refine (mul_le_mul_of_nonneg_right h'' ht0).trans_lt ?_
  rw [div_mul_eq_mul_div]
  exact (div_lt_one hsize).mpr hScore

def Checks (r : BucketRow) : Prop :=
  (r.leftFactors ++ r.rightFactors).all (fun pe => decide pe.1.Prime) = true ∧
    factorValue r.leftFactors * factorValue r.rightFactors = r.size ∧
    r.outer ≠ 0 ∧
    (r.numerator : ℚ) * quotientMassBound r.outer < r.size

instance (r : BucketRow) : Decidable r.Checks := by
  unfold Checks
  infer_instance

theorem checked_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (r : BucketRow) (h : r.Checks) (hCard : Nat.card N = r.size)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → r.minIndex ≤ H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ r.outer)
    (hQ : CosetIndexRepetition (G ⧸ N)) : CosetIndexRepetition G := by
  obtain ⟨hp,hSize,ht,hScore⟩ := h
  have ht0 : 0 ≤ quotientMassBound r.outer := by
    unfold quotientMassBound
    rw [dif_neg ht]
    refine (show 0 ≤ divisorRating r.outer 1 by
      unfold divisorRating divisorSum
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans ?_
    exact Finset.le_sup' _ (Nat.one_mem_divisors.mpr ht)
  have ha (pe : ℕ × ℕ) (he : pe ∈ r.leftFactors ++ r.rightFactors) : pe.1.Prime :=
    of_decide_eq_true ((List.all_eq_true.mp hp) pe he)
  exact r.extension_of_check N
    (fun pe hpe => ha pe (List.mem_append.mpr (Or.inl hpe)))
    (fun pe hpe => ha pe (List.mem_append.mpr (Or.inr hpe)))
    hSize ht ht0 hScore hCard hm hDiv hQ
end BucketRow

#print axioms BucketRow.extension_of_check
#print axioms BucketRow.checked_extension
#print axioms divisorTail_le_split
#print axioms divisorTail_le_buckets

end HS.AlmostSimple
