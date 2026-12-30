import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeInterior
import NT.DynamicalSystems.BasinCrisis.NewtonLogRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonLogPivot

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The log-response comparison on a fixed interior strip. Compare
the whole free direction to the pure slow direction, rather than
estimating the active small gaps in the full correction solve. -/
theorem fixed_log_pivot_from_free_direction {V H ε L b d : ℝ} (hH : 0 < H) (hε : 0 < ε)
    (hL : 0 ≤ L) (pq : NewtonDirections (NewtonAnalytic V))
    (J : NewtonDirections (NewtonAnalytic V) →ₗ[ℂ] NewtonAnalytic H)
    (hJ : ∀ p, ‖(J p).val‖ ≤ L*newtonDirectionSize p)
    (hpq : newtonDirectionSize (pq-newtonPureSlow V) ≤ d)
    (hPure : ‖(J (newtonPureSlow V)+ (2*(ε:ℂ)) • (1:NewtonAnalytic H)).val‖ ≤ b)
    (hSmall : b+L*d ≤ ε) :
    ε ≤ ‖newtonMean hH (J pq)‖ := by
  let c := (2*(ε:ℂ)) • (1:NewtonAnalytic H)
  have hc : newtonMean hH c = 2*(ε:ℂ) := by
    change newtonMean hH ((2*(ε:ℂ)) • (1:NewtonAnalytic H)) = _
    rw [map_smul,newtonMean_one,smul_eq_mul,mul_one]
  have hErr : ‖(J pq+c).val‖ ≤ ε := by
    have he : J pq+c = (J (newtonPureSlow V)+c)+J (pq-newtonPureSlow V) := by
      rw [map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hPure
      ((hJ _).trans (mul_le_mul_of_nonneg_left hpq hL))).trans hSmall)
  have hh : ‖newtonMean hH (J pq) - (-(2*(ε:ℂ)))‖ ≤ ε := by
    rw [sub_neg_eq_add,← hc,← map_add]
    exact (norm_stripMean_le hH _).trans hErr
  have hl := norm_sub_norm_le (-(2*(ε:ℂ))) (newtonMean hH (J pq))
  have hcast : 2*(ε:ℂ) = ((2*ε:ℝ):ℂ) := by push_cast; rfl
  rw [norm_neg,hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_sub_rev,← hcast] at hl
  linarith

/-- The reference comparison for the pure slow input of the actual
log operator. The reference slow multiplier derivative is the
constant `-2ε`; the perturbation is measured at the fixed width. -/
theorem actual_log_pure_slow_comparison {s α ε d e δ : ℝ} (hε : 0 < ε)
    (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s)
    (hH : NormalBlockBound (newtonIncrementBlock H) d)
    (hDirect : ‖H.2.2.2.val + ((2*(ε:ℂ)) • (1:NewtonAnalytic s)).val‖ ≤ e)
    (hn : ‖F.nSlow.val-1‖ ≤ δ) :
    ‖(F.logBlockResponse H + (2*(ε:ℂ)) • (1:NewtonAnalytic s)).val‖ ≤
      (32/27)*(e+(13/32)*d+δ*(2*ε)) := by
  let r := (-(2*(ε:ℂ))) • (1:NewtonAnalytic s)
  have he : ‖(2*(ε:ℂ))‖ = 2*ε := by rw [norm_mul]; simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
  have hr : ‖r.val‖ ≤ 2*ε := by
    change ‖(-(2*(ε:ℂ))) • (1:StripFunction s)‖ ≤ _
    refine (norm_smul_le _ _).trans ?_
    rw [norm_neg,he]
    exact (mul_le_mul_of_nonneg_left (newtonBudget_one (s:=s)) (by positivity)).trans_eq (mul_one _)
  have hDirect' : ‖H.2.2.2.val-r.val‖ ≤ e := by
    change ‖H.2.2.2.val - (-(2*(ε:ℂ))) • (1:StripFunction s)‖ ≤ _
    rw [neg_smul,sub_neg_eq_add]
    exact hDirect
  have h := F.logBlockResponse_reference_error H r hH hr hDirect' hn
  change ‖(F.logBlockResponse H).val + (2*(ε:ℂ)) • (1:StripFunction s)‖ ≤ _
  change ‖(F.logBlockResponse H).val - (-(2*(ε:ℂ))) • (1:StripFunction s)‖ ≤ _ at h
  rw [neg_smul,sub_neg_eq_add] at h
  exact h

/-- Third-pivot estimate for the actual linear block response on a
fixed strip and its compatible restriction to the solver's strip.
Only the fixed-width log response norm enters the smallness test. -/
theorem fixed_actual_log_pivot {V H s α ε C b d : ℝ} (hs : 0 < s) (h : s ≤ H) (hε : 0 < ε)
    (hC : 0 ≤ C)
    (F : NewtonSlowOperatorFrame H α)
    (A : NewtonDirections (NewtonAnalytic V) →ₗ[ℂ] NewtonBlockIncrement H)
    (p : NewtonDirections (NewtonAnalytic V)) (hp : newtonDirectionSize (p-newtonPureSlow V) ≤ d)
    (hA : ∀ q, NormalBlockBound (newtonIncrementBlock (A q)) (C*newtonDirectionSize q))
    (hPure : ‖(F.logBlockResponse (A (newtonPureSlow V))+
      (2*(ε:ℂ)) • (1:NewtonAnalytic H)).val‖ ≤ b)
    (hSmall : b+((5/3)*C)*d ≤ ε) :
    ε ≤ ‖newtonMean hs
      ((F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h (A p)))‖ := by
  let J := F.logBlockResponse.comp A
  have hJ (q : NewtonDirections (NewtonAnalytic V)) :
      ‖(J q).val‖ ≤ ((5/3)*C)*newtonDirectionSize q :=
    (F.logBlockResponse_bound (A q) (hA q)).trans_eq (by ring)
  have hPivot := fixed_log_pivot_from_free_direction (hs.trans_le h) hε
    (mul_nonneg (by norm_num) hC) p J hJ hp hPure hSmall
  rw [F.logBlockResponse_mean_restrict h hs (A p)]
  exact hPivot

#print axioms fixed_log_pivot_from_free_direction
#print axioms actual_log_pure_slow_comparison
#print axioms fixed_actual_log_pivot

end
end CoupledNewtonData
end BasinCrisis
