module

public import Witness.LargeField
public import Witness.MiddleFamilyScreen
public import Witness.SmallExceptional
public import Witness.SmallQuotients

@[expose] public section

open Real
namespace HS.AlmostSimple

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

/-- Transfer real-valued analytic estimates back to the literal rational
socle and quotient masses of the group-to-row proof. -/
theorem normal_extension_of_real_screen {t : ℕ} (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t)
    (hQ : CosetIndexRepetition (G ⧸ N))
    (h : (kernelMass N:ℝ)*(quotientMassBound t:ℝ)<1) : CosetIndexRepetition G :=
  normal_extension N ht hDiv hQ (by exact_mod_cast h)

theorem extension_large_field_linear_two {t : ℕ} {x : ℝ} (hx : 12≤x)
    (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t) (hQ : CosetIndexRepetition (G ⧸ N))
    (hOuter : (t:ℝ)≤2*x)
    (hj : (kernelMass N:ℝ)≤3*(5+logb 2 x)*log (4*x)/(2:ℝ)^x) : CosetIndexRepetition G :=
  normal_extension_of_real_screen N ht hDiv hQ (largeField_linear_two hx hOuter hj)

theorem extension_large_field_other_classical {t : ℕ} {x : ℝ} (hx : 12≤x)
    (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t) (hQ : CosetIndexRepetition (G ⧸ N))
    (hOuter : (t:ℝ)≤24*x)
    (hj : (kernelMass N:ℝ)≤3*(31+logb 2 x)*log (144*x)/(2:ℝ)^(2*x)) :
    CosetIndexRepetition G :=
  normal_extension_of_real_screen N ht hDiv hQ (largeField_other_classical hx hOuter hj)

theorem extension_large_field_exceptional {t : ℕ} {x : ℝ} (hx : 12≤x)
    (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t) (hQ : CosetIndexRepetition (G ⧸ N))
    (hOuter : (t:ℝ)≤6*x)
    (hj : (kernelMass N:ℝ)≤3*(166+logb 2 x)*log (248*x)/(2:ℝ)^(2*x)) :
    CosetIndexRepetition G :=
  normal_extension_of_real_screen N ht hDiv hQ (largeField_exceptional hx hOuter hj)

theorem extension_middle_dimension (n q : ℕ) (hn : 13≤n) (hn' : n≤31) (hq : 2≤q)
    (unitary : Bool) {t : ℕ} (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t)
    (hQ : CosetIndexRepetition (G ⧸ N))
    (hOuter : (t:ℝ)≤2*n*logb 2 (q:ℝ))
    (hTwo : q=2 → quotientMassBound t≤2)
    (hJ : (kernelMass N:ℝ)≤3*log ((n:ℝ)^2*log (q:ℝ))*
      (middleA n unitary (decide (q=2)) (q:ℚ):ℝ)) :
    CosetIndexRepetition G :=
  normal_extension_of_real_screen N ht hDiv hQ
    (middle_family_screen n q hn hn' hq unitary hOuter hTwo hJ)

theorem extension_high_dimension (n q : ℕ) (hn : 32≤n) (hq : 2≤q)
    {t : ℕ} (ht : t≠0) (hDiv : Nat.card (G ⧸ N) ∣ t) (hQ : CosetIndexRepetition (G ⧸ N))
    (hOuter : (t:ℝ)≤2*n*logb 2 (q:ℝ))
    (hJ : (kernelMass N:ℝ)≤36*n^2*√(q:ℝ)/(q:ℝ)^(n-3)) :
    CosetIndexRepetition G :=
  normal_extension_of_real_screen N ht hDiv hQ (high_dimension_screen n q t hn hq hOuter hJ)

theorem extension_small_exceptional (e : ExceptionalFamily) (q f : ℕ)
    (hq : 2≤q) (hq' : q<4096) (hf : 1≤f) (hPow : 2^f≤q)
    (hValid : smallExceptionalValid e q f)
    (hOrder : 1<Nat.card N) (hSize : Nat.card N≤q^e.r)
    {t : ℕ} (ht : t=e.c*f) (hDiv : Nat.card (G ⧸ N) ∣ t) (hQ : CosetIndexRepetition (G ⧸ N))
    (hJ : (kernelMass N:ℝ)≤
      3*(e.C+Nat.clog 2 (Nat.clog 2 q))*log (log (Nat.card N:ℝ))/(e.indexLower q:ℝ)) :
    CosetIndexRepetition G := by
  have hc : 0<e.c := by cases e <;> decide
  have ht' : t≠0 := ht ▸ (Nat.mul_pos hc (by omega : 0<f)).ne'
  exact normal_extension_of_real_screen N ht' hDiv hQ
    (smallExceptional_screen e q f hq hq' hf hPow hValid hOrder hSize ht hJ)

theorem extension_suzuki_eight (hSize : Nat.card N=29120)
    (hm : ∀ H : Subgroup N, H ≠ ⊤ → 65≤H.index)
    (hDiv : Nat.card (G ⧸ N) ∣ 3) :
    CosetIndexRepetition G := by
  have hTail := kernelMass_le_divisor_tail (X := N) 65 hm
  rw [hSize, Nat.cast_ofNat] at hTail
  have hM : 0 ≤ quotientMassBound 3 := by decide +kernel
  have hsmall := mul_le_mul_of_nonneg_right hTail hM
  rw [suzuki_eight_tail_screen] at hsmall
  have hQ := cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_three (k:=1) hDiv
  exact normal_extension N (by decide : (3:ℕ)≠0) hDiv hQ
    (hsmall.trans_lt (by norm_num))

#print axioms extension_large_field_linear_two
#print axioms extension_large_field_other_classical
#print axioms extension_large_field_exceptional
#print axioms extension_middle_dimension
#print axioms extension_high_dimension
#print axioms extension_small_exceptional
#print axioms extension_suzuki_eight

end HS.AlmostSimple
