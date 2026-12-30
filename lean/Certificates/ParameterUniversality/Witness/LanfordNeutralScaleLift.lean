import Witness.LanfordActualSignedCenters
import Witness.FlipSecantFactor

namespace FeigenbaumTangency.LanfordFlipBox
open Function
noncomputable section

/-- Undo critical-value normalization and all dyadic rescalings at
arbitrary points, including noncritical periodic points. -/
theorem finite_return_dilation {G : ℝ→ℝ→ℝ} {t : ℝ} {k : ℕ}
    (h0 : G t 0≠0) (hk : realReturnScale (G t) k≠0) (x : ℝ) :
    let a := realReturnScale (G t) k
    (G t)^[2^k] (a*x)=a*finiteNormalizedTimeReturn G k t x := by
  let F := normalizeCriticalValue (G t)
  have hf : F 0=1 := by change G t (G t 0*0)/G t 0=1; rw [mul_zero,div_self h0]
  have hs : realReturnScale F k=realReturnScale (G t) k/G t 0 := by
    unfold realReturnScale
    rw [normalizeCriticalValue_iterate_eq h0,mul_zero]
  have hn : realReturnScale F k≠0 := hs.symm ▸ div_ne_zero hk h0
  let a := realReturnScale (G t) k
  change (G t)^[2^k] (a*x)=a*((normalizedRealReturn^[k]) F) x
  rw [normalizedRealReturn_iterate_scale hf hn]
  change (G t)^[2^k] (a*x)=a*((F^[2^k]) (realReturnScale F k*x)/realReturnScale F k)
  rw [hs,normalizeCriticalValue_iterate_eq h0]
  have ht : G t 0*(realReturnScale (G t) k/G t 0*x)=a*x := by unfold a; field_simp
  rw [ht]
  unfold a
  field_simp

theorem neutral_two_scale_lift {G : ℝ→ℝ→ℝ} {t x μ : ℝ} {k : ℕ}
    (h0 : G t 0≠0) (hk : realReturnScale (G t) k≠0)
    (hper : minimalPeriod (finiteNormalizedTimeReturn G k t) x=2)
    (hd : HasDerivAt ((finiteNormalizedTimeReturn G k t)^[2]) μ x) :
    let y := realReturnScale (G t) k*x
    minimalPeriod (G t) y=2^(k+1) ∧ HasDerivAt ((G t)^[2^(k+1)]) μ y := by
  let a := realReturnScale (G t) k
  let H := finiteNormalizedTimeReturn G k t
  let T := (G t)^[2^k]
  have hrel (z : ℝ) : T (a*z)=a*H z := finite_return_dilation h0 hk z
  have hit (m : ℕ) (z : ℝ) : (T^[m]) (a*z)=a*(H^[m]) z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hrel]
  have hn : a≠0 := hk
  have he : minimalPeriod T (a*x)=minimalPeriod H x := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro m
    change (T^[m]) (a*x)=a*x ↔ (H^[m]) x=x
    rw [hit,mul_right_inj' hn]
  obtain ⟨hleast,heq⟩ := dyadic_pair_lifts_to_actual_period (f:=G t) k (he.trans hper)
  refine ⟨hleast,?_⟩
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ => y/a) (1/a) (a*x) := (hasDerivAt_id _).div_const a
  have hdx : HasDerivAt (H^[2]) μ ((a*x)/a) := by
    rw [mul_div_cancel_left₀ _ hn]
    exact hd
  have hcomp := (hdx.comp (a*x) hlin).const_mul a
  rw [show a*(μ*(1/a))=μ by field_simp] at hcomp
  apply hcomp.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro y
  change (T^[2]) y=a*(H^[2]) (y/a)
  rw [←hit,mul_div_cancel₀ _ hn]

#print axioms finite_return_dilation
#print axioms neutral_two_scale_lift
end
end FeigenbaumTangency.LanfordFlipBox
