import Witness.LanfordRealDeepNormalization
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace FeigenbaumTangency
open Function
noncomputable section

theorem normalizeCriticalValue_iterate_eq {G : ℝ→ℝ} (hs : G 0≠0) (m : ℕ) (x : ℝ) :
    ((normalizeCriticalValue G)^[m]) x=(G^[m]) (G 0*x)/G 0 := by
  induction m with
  | zero =>
    simp only [iterate_zero_apply]
    rw [mul_comm,mul_div_cancel_right₀ _ hs]
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    unfold normalizeCriticalValue
    rw [show G 0*((G^[m]) (G 0*x)/G 0)=(G^[m]) (G 0*x) by field_simp]

/-- On the domain of the normalized return, the center section is endpoint
value zero. The least-period statement also requires the preceding raw
critical scale to be nonzero, so lower periods are excluded. -/
theorem normalizedRealReturn_endpoint_zero_iff_exact_dyadic_center
    {G : ℝ→ℝ} (h0 : G 0=1) (n : ℕ) (hn : realReturnScale G n≠0) :
    ((normalizedRealReturn^[n]) G) 1=0 ↔ minimalPeriod G (0:ℝ)=2^(n+1) := by
  have hEnd : ((normalizedRealReturn^[n]) G) 1=realReturnScale G (n+1)/realReturnScale G n := by
    rw [normalizedRealReturn_iterate_scale h0 hn]
    change (G^[2^n]) (realReturnScale G n*1)/realReturnScale G n =
      realReturnScale G (n+1)/realReturnScale G n
    rw [mul_one,realReturnScale_succ]
  have hPrev : ¬ IsPeriodicPt G (2^n) (0:ℝ) := hn
  rw [hEnd,div_eq_zero_iff,or_iff_left hn]
  change IsPeriodicPt G (2^(n+1)) (0:ℝ) ↔ _
  refine ⟨fun h => ?_,fun h => ?_⟩
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact minimalPeriod_eq_prime_pow hPrev h
  · rw [← h]
    exact isPeriodicPt_minimalPeriod G 0

/-- The raw family and its critically normalized version have exactly the
same least periods at zero. The displayed equation cuts out the actual
least-period stratum, including the nonzero previous-return condition. -/
theorem exact_dyadic_center_iff_critically_normalized_endpoint
    {G : ℝ→ℝ} (hs : G 0≠0) (n : ℕ) :
    minimalPeriod G (0:ℝ)=2^(n+1) ↔
      realReturnScale G n≠0 ∧ ((normalizedRealReturn^[n]) (normalizeCriticalValue G)) 1=0 := by
  have h0 : normalizeCriticalValue G 0=1 := by
    unfold normalizeCriticalValue
    rw [mul_zero,div_self hs]
  have hScale (m : ℕ) : realReturnScale (normalizeCriticalValue G) m=realReturnScale G m/G 0 := by
    unfold realReturnScale
    rw [normalizeCriticalValue_iterate_eq hs,mul_zero]
  have hPeriod : minimalPeriod (normalizeCriticalValue G) 0=minimalPeriod G 0 := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro m
    change ((normalizeCriticalValue G)^[m]) 0=0 ↔ (G^[m]) 0=0
    rw [normalizeCriticalValue_iterate_eq hs,mul_zero,div_eq_zero_iff,or_iff_left hs]
  constructor
  · intro hp
    have hn : realReturnScale G n≠0 := by
      intro hz
      have hLe := (show IsPeriodicPt G (2^n) (0:ℝ) from hz).minimalPeriod_le (by positivity)
      rw [hp,pow_succ] at hLe
      have hPos : 0<(2:ℕ)^n := by positivity
      omega
    have hNorm : realReturnScale (normalizeCriticalValue G) n≠0 :=
      hScale n ▸ div_ne_zero hn hs
    exact ⟨hn,(normalizedRealReturn_endpoint_zero_iff_exact_dyadic_center h0 n hNorm).2
      (hPeriod.trans hp)⟩
  · rintro ⟨hn,hend⟩
    have hNorm : realReturnScale (normalizeCriticalValue G) n≠0 :=
      hScale n ▸ div_ne_zero hn hs
    exact hPeriod.symm.trans
      ((normalizedRealReturn_endpoint_zero_iff_exact_dyadic_center h0 n hNorm).1 hend)

#print axioms exact_dyadic_center_iff_critically_normalized_endpoint
end
end FeigenbaumTangency
