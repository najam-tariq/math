module

public import Witness.ExceptionalOrder

@[expose] public section

/-! Lower bounds deduced from the arithmetic inside the minimum-degree
formulas in Table 5 (Garonzi–Margolis). The hypotheses connecting the
degrees to a given group's subgroups are kept explicit. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

open ExceptionalFamily

def degree (q : ℕ) : ExceptionalFamily → ℕ
  | suzuki => q^2+1
  | ree => q^3+1
  | g2 => if q=3 then 351 else if q=4 then 416 else (q^6-1)/(q-1)
  | d4Twisted => (q+1)*(q^8+q^4+1)
  | f4Twisted => (q^6+1)*(q+1)*(q^3+1)
  | f4 => (q^4+1)*((q^12-1)/(q-1))
  | e6 => ((q^9-1)/(q-1))*(q^8+q^4+1)
  | e6Twisted => ((q^12-1)/(q-1))*(q^6-q^3+1)*(q^4+1)
  | e7 => ((q^14-1)/(q-1))*(q^9+1)*(q^5+1)
  | e8 => ((q^30-1)/(q-1))*(q^12+1)*(q^10+1)*(q^6+1)

theorem geom_low {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    q^n ≤ (q^(n+1)-1)/(q-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q-1)).2
  have h : 1 ≤ q^n := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ,Nat.mul_sub,mul_one]
  omega

theorem twisted_low {q : ℕ} (hq : 2 ≤ q) : q^5 ≤ q^6-q^3+1 := by
  have he : q^3 ≤ q^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm : q^5 * 2 ≤ q^6 := by
    rw [show (6:ℕ) = 5+1 by decide,pow_succ]
    exact Nat.mul_le_mul_left _ hq
  omega

#print axioms geom_low
#print axioms twisted_low
theorem degree_lower (e : ExceptionalFamily) {q : ℕ} (hq : 2 ≤ q) (hv : firstField e ≤ q) :
    q^minPower e ≤ degree q e := by
  cases e <;> simp only [minPower,degree,firstField] at *
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · rw [if_neg (by omega),if_neg (by omega)]
    exact geom_low hq 5
  · calc
      _ = q*q^8 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  · calc
      _ = q^6*q*q^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · calc
      _ = q^4*q^11 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (geom_low hq 11)
  · calc
      _ = q^8*q^8 := by ring
      _ ≤ _ := Nat.mul_le_mul (geom_low hq 8) (by omega)
  · calc
      _ = q^11*q^5*q^4 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (geom_low hq 11) (twisted_low hq)) (by omega)
  · calc
      _ ≤ q^27 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = q^13*q^9*q^5 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (geom_low hq 13) (by omega)) (by omega)
  · calc
      _ ≤ q^57 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = q^29*q^12*q^10*q^6 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (geom_low hq 29) (by omega)) (by omega)) (by omega)

#print axioms degree_lower

end
end HS.AlmostSimple.Weighted
