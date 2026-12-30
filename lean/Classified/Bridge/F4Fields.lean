module
public import Bridge.F4Two
public import Bridge.PrimeTail
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem certF4at4 : Estimate (groupOrder (2^2) .f4) (outer .f4 (2^2) 2) 163
    [(2,48),(3,6),(5,4),(7,2),(13,2),(17,2),(241,1),(257,1)] := by decide +kernel
#print axioms certF4at4

theorem certF4at8 : Estimate (groupOrder (2^3) .f4) (outer .f4 (2^3) 3) 460
    [(2,72),(3,10),(5,2),(7,4),(13,2),(17,1),(19,2),(37,1),(73,2),(109,1),(241,1)] := by decide +kernel
#print axioms certF4at8

theorem certF4at16 : Estimate (groupOrder (2^4) .f4) (outer .f4 (2^4) 4) 222
    [(2,96),(3,6),(5,4),(7,2),(13,2),(17,4),(97,1),(241,2),(257,2),(673,1),(65537,1)] := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,96),(3,6),(5,4),(7,2),(13,2),(17,4),(97,1),(241,2),(257,2),(673,1),(65537,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
#print axioms certF4at16

theorem certF4at32 : Estimate (groupOrder (2^5) .f4) (outer .f4 (2^5) 5) 589
    [(2,120),(3,6),(5,4),(7,2),(11,4),(13,1),(17,1),(31,4),(41,2),(61,1),(151,2),(331,2),(1321,1),(61681,1)] := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change ∀ pe ∈ ([(2,120),(3,6),(5,4),(7,2),(11,4),(13,1),(17,1),(31,4),(41,2),(61,1),(151,2),(331,2),(1321,1),(61681,1)] : List (ℕ × ℕ)), pe.1.Prime
  norm_num [List.forall_mem_cons]
#print axioms certF4at32

theorem certF4at3 : Estimate (groupOrder (3^1) .f4) (outer .f4 (3^1) 1) 97
    [(2,15),(3,24),(5,2),(7,2),(13,2),(41,1),(73,1)] := by decide +kernel
#print axioms certF4at3

theorem certF4at5 : Estimate (groupOrder (5^1) .f4) (outer .f4 (5^1) 1) 101
    [(2,15),(3,6),(5,24),(7,2),(13,2),(31,2),(313,1),(601,1)] := by decide +kernel
#print axioms certF4at5

theorem f4_check : ∀ j ∈ List.range 15, threshold .f4 8 7 (j+1) := by decide +kernel

theorem f4_growth {f : ℕ} (hf : 6 ≤ f) :
    (68 * quotientMassBound (2*f))^24 < ((2^f:ℕ):ℚ)^32 := by
  by_cases h : 16 ≤ f
  · have ht := eventual (C:=136) (b:=2) (e:=32) h (by decide +kernel) (by decide)
    have he : 68 * quotientMassBound (2*f) ≤ ((136*f:ℕ):ℚ) := by
      have := outer_crude (2*f)
      push_cast at *
      linarith
    exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (quotientMass_nonneg _)) he 24).trans_lt
      (by exact_mod_cast ht)
  · interval_cases f <;> decide +kernel

#print axioms f4_growth
#print axioms f4_check
end HS.Classified
