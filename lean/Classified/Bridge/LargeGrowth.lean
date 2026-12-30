module
public import Bridge.Growth
public import Bridge.PrimeTail
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem large_growth {f : ℕ} (hf : 9 ≤ f) :
    (68 * quotientMassBound f)^24 < ((2^f:ℕ):ℚ)^20 := by
  by_cases h : 16 ≤ f
  · have ht := eventual (C:=68) (b:=2) (e:=20) h (by decide +kernel) (by decide)
    have he : 68 * quotientMassBound f ≤ ((68*f:ℕ):ℚ) := by
      have := outer_crude f
      push_cast at *
      linarith
    exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (quotientMass_nonneg _)) he 24).trans_lt
      (by exact_mod_cast ht)
  · interval_cases f <;> decide +kernel

#print axioms large_growth
end HS.Classified
