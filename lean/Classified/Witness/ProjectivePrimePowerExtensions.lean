module

public import Witness.ProjectiveRankTwoOuter
public import Witness.ProjectivePrimeExtensions
public import Witness.ClassicalLog
public import Witness.AlternatingFiveExtension

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.RankTwo

private def quotientOrderChecked (t : ℕ) : Prop :=
  t ∣ 12 ∨ t ∣ 8 ∨ t ∣ 9 ∨ t.Prime ∨
    ∀ m ∈ t.divisors, ((m.divisors).erase m).sum id < m

private instance (t : ℕ) : Decidable (quotientOrderChecked t) := by
  unfold quotientOrderChecked
  infer_instance

private theorem quotient_repetition_of_checked {G : Type} [Group G] [Finite G] {t : ℕ}
    (ht : t ≠ 0) (hc : quotientOrderChecked t) (hG : Nat.card G ∣ t) :
    CosetIndexRepetition G := by
  rcases hc with hd | hd | hd | hp | hs
  · exact cosetIndexRepetition_of_card_dvd_twelve (hG.trans hd)
  · exact cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=3) (hG.trans hd)
  · exact cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_three (k:=2) (hG.trans hd)
  · exact cosetIndexRepetition_of_card_dvd_prime_power hp (k:=1) (by simpa using hG)
  · intro n hn H g hpart
    apply partition_repetition_of_order_envelope hn H g hpart ((Nat.card G).divisors.erase (Nat.card G))
    · intro i hi
      apply Finset.mem_erase.mpr
      have hlt : Nat.card (H i) < Nat.card G := by
        have h := Nat.mul_le_mul_left (Nat.card (H i))
          (Subgroup.one_lt_index_of_ne_top hi)
        rw [Nat.mul_two,(H i).card_mul_index] at h
        have hp : 0 < Nat.card (H i) := Nat.card_pos
        omega
      exact ⟨hlt.ne,Nat.mem_divisors.mpr ⟨(H i).card_subgroup_dvd_card,Nat.card_pos.ne'⟩⟩
    · exact hs _ (Nat.mem_divisors.mpr ⟨hG,ht⟩)

/-- A list of prime-power products computes the divisor sums without
repeated equality comparisons during finite-set insertion. The list can
overcount; its set of values is the factored divisor envelope. -/
private def factorDivisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap (fun i => (factorDivisorList fs).map (p^i * ·))

private theorem factorDivisorList_toFinset (fs : List (ℕ × ℕ)) :
    (factorDivisorList fs).toFinset = factorDivisors fs := by
  induction fs with
  | nil => simp [factorDivisorList,factorDivisors]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    ext d
    simp only [factorDivisorList,factorDivisors,List.mem_toFinset,List.mem_flatMap,
      List.mem_range,List.mem_map,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨i,hi,z,hz,rfl⟩
      exact ⟨p^i,⟨i,hi,rfl⟩,z,ih ▸ List.mem_toFinset.mpr hz,rfl⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,z,hz,rfl⟩
      exact ⟨i,hi,z,List.mem_toFinset.mp (ih.symm ▸ hz),rfl⟩

structure ProjectivePowerRow where
  prime : ℕ
  exponent : ℕ
  indexLower : ℕ
  orderFactors : List (ℕ × ℕ)

namespace ProjectivePowerRow

def fieldOrder (r : ProjectivePowerRow) : ℕ := r.prime ^ r.exponent

def size (r : ProjectivePowerRow) : ℕ :=
  r.fieldOrder * (r.fieldOrder^2-1) / (2:ℕ).gcd (r.fieldOrder-1)

def outer (r : ProjectivePowerRow) : ℕ :=
  (2:ℕ).gcd (r.fieldOrder-1)*r.exponent

private def retainOrder (r : ProjectivePowerRow) (keep : ℕ → Bool) (d : ℕ) : Bool :=
  (decide (d ≤ r.size/r.indexLower)) && keep (r.size/d)

def envelope (r : ProjectivePowerRow) (keep : ℕ → Bool := fun _ => true) : Finset ℕ :=
  (factorDivisors r.orderFactors).filter (fun d => r.retainOrder keep d)

private def orderList (r : ProjectivePowerRow) (keep : ℕ → Bool) : List ℕ :=
  (factorDivisorList r.orderFactors).filter (r.retainOrder keep)

private theorem envelope_sum_le (r : ProjectivePowerRow) (keep : ℕ → Bool) :
    (r.envelope keep).sum id ≤ (r.orderList keep).sum := by
  have he : (r.orderList keep).toFinset = r.envelope keep := by
    ext d
    simp [orderList,envelope,← factorDivisorList_toFinset]
  rw [← he]
  simpa only [List.map_id_fun, id_eq] using sum_toFinset_le_map_sum (r.orderList keep) id

def score (r : ProjectivePowerRow) (keep : ℕ → Bool := fun _ => true) : ℚ :=
  (((r.orderList keep).sum : ℕ) / (r.size : ℚ)) * quotientMassBound r.outer

/-- The exact score test after obtaining a lower bound for subgroup
index. The lower bound can come from any verified group argument. -/
def EnvelopeCheck (r : ProjectivePowerRow) (keep : ℕ → Bool := fun _ => true) : Prop :=
  3 < r.fieldOrder ∧ r.prime.Prime ∧ 0 < r.indexLower ∧
  factorValue r.orderFactors = r.size ∧
  r.orderFactors.all (fun pe => decide pe.1.Prime) = true ∧
  r.outer ≠ 0 ∧ quotientOrderChecked r.outer ∧ r.score keep < 1

instance (r : ProjectivePowerRow) (keep : ℕ → Bool) : Decidable (r.EnvelopeCheck keep) := by
  unfold EnvelopeCheck
  infer_instance

def Check (r : ProjectivePowerRow) : Prop :=
  r.indexLower.Prime ∧ r.indexLower ∣ r.size ∧ r.EnvelopeCheck

instance (r : ProjectivePowerRow) : Decidable r.Check := by
  unfold Check
  infer_instance

theorem extension_of_index_bound (r : ProjectivePowerRow) {keep : ℕ → Bool} (hr : r.EnvelopeCheck keep)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1)
    (hIndex : ∀ H : Subgroup N, H ≠ ⊤ → r.indexLower ≤ H.index)
    (hKeep : ∀ H : Subgroup N, H ≠ ⊤ → keep H.index = true) :
    CosetIndexRepetition G := by
  obtain ⟨_,hp,hm,hfactor,hf,ht,hQ,hscore⟩ := hr
  letI : Fact r.prime.Prime := ⟨hp⟩
  have hpCard := pslTwo_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
  rw [hK] at hpCard
  have hCard : Nat.card N = r.size := (Nat.card_congr e.toEquiv).trans hpCard
  have hOuter := pslTwo_outer_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
  rw [hK] at hOuter
  change Nat.card (OuterAut (PSL(2,K))) = r.outer at hOuter
  have hDiv := quotient_card_dvd_outer N hC
  rw [(Nat.card_congr (outerAutCongr e).toEquiv).trans hOuter] at hDiv
  have hActualQ : CosetIndexRepetition (G ⧸ N) := quotient_repetition_of_checked ht hQ hDiv
  have hFactors : ∀ pe ∈ r.orderFactors, pe.1.Prime := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hf
  have hBound (H : Subgroup N) (hH : H ≠ ⊤) : Nat.card H ∈ r.envelope keep := by
    have hi := hIndex H hH
    have hSize := Nat.mul_le_mul_left (Nat.card H) hi
    rw [H.card_mul_index,hCard] at hSize
    have hd := H.card_subgroup_dvd_card
    rw [hCard] at hd
    unfold envelope
    rw [factorDivisors_correct hFactors,hfactor]
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hd,hCard ▸ (Nat.card_pos.ne' : Nat.card N ≠ 0)⟩,?_⟩
    have he : r.size / Nat.card H = H.index := by
      rw [← hCard,← H.card_mul_index,mul_comm,Nat.mul_div_cancel _ Nat.card_pos]
    simp only [retainOrder,Bool.and_eq_true,decide_eq_true_eq,he]
    exact ⟨(Nat.le_div_iff_mul_le hm).mpr hSize,hKeep H hH⟩
  have hMass := kernelMass_le_order_sum (X:=N) (r.envelope keep) hBound
  rw [← Nat.cast_sum,hCard] at hMass
  have hSum : (↑((r.envelope keep).sum id):ℚ) ≤ ((r.orderList keep).sum:ℚ) := by
    exact_mod_cast envelope_sum_le r keep
  have hBound' := hMass.trans (div_le_div_of_nonneg_right hSum (by positivity))
  exact normal_extension N ht hDiv hActualQ
    ((mul_le_mul_of_nonneg_right hBound' (quotientMass_nonneg _)).trans_lt hscore)

/-- In the original rows a prime divisor of the order gives the index
bound through the faithful coset action. -/
theorem extension_of_checked (r : ProjectivePowerRow) (hr : r.Check)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  obtain ⟨hm,hmd,hr⟩ := hr
  letI : Fact r.prime.Prime := ⟨hr.2.1⟩
  letI := pslTwo_isSimpleGroup_of_card_gt_three (K:=K) (hK.symm ▸ hr.1)
  letI := e.isSimpleGroup
  have hpCard := pslTwo_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
  rw [hK] at hpCard
  have hCard : Nat.card N = r.size := (Nat.card_congr e.toEquiv).trans hpCard
  have hN : r.indexLower ∣ Nat.card N := hCard.symm ▸ hmd
  exact r.extension_of_index_bound hr hK N e hC
    (fun H hH => hm.dvd_factorial.mp (hN.trans (card_dvd_index_factorial_of_simple H hH)))
    (fun _ _ => rfl)

end ProjectivePowerRow

/-- Certified nonprime field orders from the range below 4096. -/
def checkedProjectivePowerRows : List ProjectivePowerRow := [
  ⟨2,4,17,[(2,4),(3,1),(5,1),(17,1)]⟩,
  ⟨2,5,31,[(2,5),(3,1),(11,1),(31,1)]⟩,
  ⟨3,4,41,[(2,4),(3,4),(5,1),(41,1)]⟩,
  ⟨11,2,61,[(2,3),(3,1),(5,1),(11,2),(61,1)]⟩,
  ⟨5,3,31,[(2,2),(3,2),(5,3),(7,1),(31,1)]⟩,
  ⟨2,7,127,[(2,7),(3,1),(43,1),(127,1)]⟩,
  ⟨3,5,61,[(2,2),(3,5),(11,2),(61,1)]⟩,
  ⟨2,8,257,[(2,8),(3,1),(5,1),(17,1),(257,1)]⟩,
  ⟨17,2,29,[(2,5),(3,2),(5,1),(17,2),(29,1)]⟩,
  ⟨7,3,43,[(2,3),(3,2),(7,3),(19,1),(43,1)]⟩,
  ⟨19,2,181,[(2,3),(3,2),(5,1),(19,2),(181,1)]⟩,
  ⟨2,9,73,[(2,9),(3,3),(7,1),(19,1),(73,1)]⟩,
  ⟨23,2,53,[(2,4),(3,1),(5,1),(11,1),(23,2),(53,1)]⟩,
  ⟨5,4,313,[(2,4),(3,1),(5,4),(13,1),(313,1)]⟩,
  ⟨3,6,73,[(2,3),(3,6),(5,1),(7,1),(13,1),(73,1)]⟩,
  ⟨29,2,421,[(2,3),(3,1),(5,1),(7,1),(29,2),(421,1)]⟩,
  ⟨31,2,37,[(2,6),(3,1),(5,1),(13,1),(31,2),(37,1)]⟩,
  ⟨2,10,41,[(2,10),(3,1),(5,2),(11,1),(31,1),(41,1)]⟩,
  ⟨37,2,137,[(2,3),(3,2),(5,1),(19,1),(37,2),(137,1)]⟩,
  ⟨41,2,41,[(2,4),(3,1),(5,1),(7,1),(29,2),(41,2)]⟩,
  ⟨43,2,43,[(2,3),(3,1),(5,2),(7,1),(11,1),(37,1),(43,2)]⟩,
  ⟨2,11,683,[(2,11),(3,1),(23,1),(89,1),(683,1)]⟩,
  ⟨3,7,1093,[(2,2),(3,7),(547,1),(1093,1)]⟩,
  ⟨13,3,157,[(2,2),(3,2),(7,1),(13,3),(61,1),(157,1)]⟩,
  ⟨47,2,47,[(2,5),(3,1),(5,1),(13,1),(17,1),(23,1),(47,2)]⟩,
  ⟨7,4,1201,[(2,5),(3,1),(5,2),(7,4),(1201,1)]⟩,
  ⟨53,2,281,[(2,3),(3,3),(5,1),(13,1),(53,2),(281,1)]⟩,
  ⟨5,5,521,[(2,2),(3,1),(5,5),(11,1),(71,1),(521,1)]⟩,
  ⟨59,2,1741,[(2,3),(3,1),(5,1),(29,1),(59,2),(1741,1)]⟩,
  ⟨61,2,1861,[(2,3),(3,1),(5,1),(31,1),(61,2),(1861,1)]⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem projectivePowerRows_checked :
    ∀ r ∈ checkedProjectivePowerRows, r.Check := by
  decide +kernel

theorem projectivePowerRows_extension
    (r : ProjectivePowerRow) (hr : r ∈ checkedProjectivePowerRows)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G :=
  r.extension_of_checked (projectivePowerRows_checked r hr) hK N e hC

#print axioms projectivePowerRows_checked
#print axioms projectivePowerRows_extension

end HS.AlmostSimple.RankTwo
