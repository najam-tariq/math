import NT.DynamicalSystems.InformationDimension.PrefixReadout
import NT.DynamicalSystems.InformationDimension.BakerTrap

open Set Filter Real MeasureTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section
namespace Params

variable (P : Params)

/-- The exact geometric branch on the angular itinerary, and its
complementary stable contraction, have the given log multipliers. -/
theorem log_phase_expansion (i : Bool) : log (1/P.phaseWidth i) = P.info i := by
  rw [log_div one_ne_zero (P.phaseWidth_pos i).ne',log_one,zero_sub]
  cases i <;> rfl

theorem phase_log_rate_pos : 0<P.B := by
  have hb₀ : 0<P.b₀ := neg_pos.mpr (log_neg P.cut_pos P.cut_lt_one)
  have hb₁ : 0<P.b₁ := neg_pos.mpr (log_neg P.p_pos P.p_lt_one)
  change 0 < P.b₀+(P.b₁-P.b₀)*P.p
  have hh : P.b₀+(P.b₁-P.b₀)*P.p = (1-P.p)*P.b₀+P.p*P.b₁ := by ring
  rw [hh]
  exact add_pos (mul_pos P.cut_pos hb₀) (mul_pos P.p_pos hb₁)

theorem prefix_one (x : Address) : prefixWord 1 x = [x 0] := rfl

theorem phase_log_rates :
    ∀ᵐ θ ∂phaseLaw,
      Tendsto (finiteAverage (fun n => log (1/P.phaseWidth (P.phaseAddress θ n)))) atTop (𝓝 P.B) ∧
      Tendsto (finiteAverage (fun n => -(P.cost (P.phaseAddress θ n)))) atTop (𝓝 (-P.A)) := by
  filter_upwards [P.phase_word_frequency] with θ hθ
  have hi := prefixReadout_time_average hθ 1 (fun w => P.info (w.headD false))
  have hc := prefixReadout_time_average hθ 1 (fun w => P.cost (w.headD false))
  simp only [prefix_one,List.headD_cons,tailAddress,add_zero] at hi hc
  have hb : (∫ x, P.info (x 0) ∂P.addressLaw) = P.B := by
    rw [P.coord_average]
    change (1-P.p)*P.b₀+P.p*P.b₁ = P.b P.p
    unfold b e
    ring
  rw [hb] at hi
  rw [P.cost_average] at hc
  refine ⟨?_,?_⟩
  · simp only [P.log_phase_expansion]
    exact hi
  · apply hc.neg.congr
    intro n
    unfold finiteAverage
    rw [Finset.sum_neg_distrib,neg_div]

theorem phase_finite_preimage {S : Set ℝ} (hS : S.Finite) :
    (P.phaseAdvance ⁻¹' S).Finite := by
  apply ((hS.image (P.phaseInsert false)).union (hS.image (P.phaseInsert true))).subset
  intro y hy
  have h := P.phaseInsert_branch_advance y
  cases hb : P.phaseBranch y
  · rw [hb] at h
    exact Or.inl ⟨_,hy,h⟩
  · rw [hb] at h
    exact Or.inr ⟨_,hy,h⟩

theorem phase_iterate_finite_preimage {S : Set ℝ} (hS : S.Finite) (n : ℕ) :
    ((P.phaseAdvance^[n]) ⁻¹' S).Finite := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have he : (P.phaseAdvance^[n+1]) ⁻¹' S =
        P.phaseAdvance ⁻¹' ((P.phaseAdvance^[n]) ⁻¹' S) := by
      ext x
      simp [Function.iterate_succ_apply]
    rw [he]
    exact P.phase_finite_preimage ih

theorem phase_ae_avoids_seams :
    ∀ᵐ θ ∂phaseLaw, ∀ n : ℕ, (P.phaseAdvance^[n]) θ ∉ ({0,P.cut} : Set ℝ) := by
  apply ae_all_iff.mpr
  intro n
  have hs : ({0,P.cut} : Set ℝ).Finite := (Set.finite_singleton _).insert _
  have hh := (P.phase_iterate_finite_preimage hs n).measure_zero (μ := (volume : Measure ℝ))
  have hzero : phaseLaw ((P.phaseAdvance^[n]) ⁻¹' ({0,P.cut} : Set ℝ)) = 0 := by
    apply nonpos_iff_eq_zero.mp
    exact ((Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Ico 0 1)) _).trans_eq hh
  exact measure_eq_zero_iff_ae_notMem.mp hzero

end Params

#print axioms Params.phase_log_rates
#print axioms Params.phase_ae_avoids_seams

end
end FOY
