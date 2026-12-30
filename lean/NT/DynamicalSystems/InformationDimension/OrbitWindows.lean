import NT.DynamicalSystems.InformationDimension.BakerTrap

open Set Filter Real MeasureTheory
open scoped Topology

namespace FOY
noncomputable section

/-- The stable address receives the current forward digit at its front. -/
def pastAfter (a x : Address) : ℕ → Address
  | 0 => a
  | n+1 => prependDigit (x n) (pastAfter a x n)

theorem pastAfter_prefix (a x : Address) (m n : ℕ) :
    prefixWord m (pastAfter a x (n+m)) =
      (prefixWord m (tailAddress n x)).reverse := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : n+(m+1)=(n+m)+1 := by omega
    conv_lhs => rw [he,pastAfter,prefixWord,tail_prependDigit,ih]
    rw [prefixWord_append,List.reverse_append]
    change x (n+m) :: (prefixWord m (tailAddress n x)).reverse =
      [tailAddress m (tailAddress n x) 0] ++ (prefixWord m (tailAddress n x)).reverse
    simp [tailAddress]

theorem Params.phase_iterate_address (P : Params) (n : ℕ) (θ : ℝ) :
    P.phaseAddress ((P.phaseAdvance^[n]) θ) = tailAddress n (P.phaseAddress θ) := by
  funext i
  change P.phaseBranch ((P.phaseAdvance^[i]) ((P.phaseAdvance^[n]) θ)) =
    P.phaseBranch ((P.phaseAdvance^[n+i]) θ)
  rw [Nat.add_comm n i,Function.iterate_add_apply]

theorem Params.phase_iterate_mem (P : Params) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ico (0:ℝ) 1) : (P.phaseAdvance^[n]) θ ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => exact hθ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact P.phaseAdvance_mem ih

namespace Strips

variable (B : Strips)

theorem chart_iterate_coded (a : Address) (θ : ℝ) (n : ℕ) :
    (B.chartStep^[n]) (B.stableCode a,θ) =
      (B.stableCode (pastAfter a (B.param.phaseAddress θ) n), (B.param.phaseAdvance^[n]) θ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,B.chartStep_coding,pastAfter,Function.iterate_succ_apply']
    rfl

theorem stable_prefix_error (a : Address) (m : ℕ) :
    |B.stableCode a - B.mapWord (prefixWord m a) 0| ≤ B.ratio^m := by
  conv_lhs => rw [B.stableCode_decomp m a, B.mapWord_difference,sub_zero,abs_mul,
    abs_of_pos (B.span_pos _)]
  have h := B.stableCode_mem (tailAddress m a)
  rw [abs_of_nonneg h.1]
  exact (mul_le_of_le_one_right (B.span_pos _).le h.2).trans
    (by simpa only [prefixWord_length] using B.span_le_ratio (prefixWord m a))

end Strips

namespace Params

variable (P : Params)

def phaseRatio : ℝ := max P.p P.cut

theorem phaseRatio_pos : 0<P.phaseRatio := P.p_pos.trans_le (le_max_left _ _)

theorem phaseRatio_lt_one : P.phaseRatio<1 := max_lt P.p_lt_one P.cut_lt_one

theorem phaseWidth_le_ratio (b : Bool) : P.phaseWidth b ≤ P.phaseRatio := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem phaseWordWidth_le_ratio (w : List Bool) :
    P.phaseWordWidth w ≤ P.phaseRatio^w.length := by
  induction w with
  | nil => simp [phaseWordWidth]
  | cons b w ih =>
    rw [phaseWordWidth,List.length_cons,pow_succ']
    exact mul_le_mul (P.phaseWidth_le_ratio b) ih (P.phaseWordWidth_pos _).le P.phaseRatio_pos.le

theorem phase_prefix_error {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) (m : ℕ) :
    |θ - P.phaseWordMap (prefixWord m (P.phaseAddress θ)) 0| ≤ P.phaseRatio^m := by
  let w := prefixWord m (P.phaseAddress θ)
  have hlen : w.length = m := prefixWord_length _ _
  have hc : θ ∈ (P.phaseAddress ⁻¹' Strips.addressCylinder w) ∩ Ico (0:ℝ) 1 := by
    refine ⟨?_,hθ⟩
    change prefixWord w.length (P.phaseAddress θ) = w
    rw [hlen]
  rw [P.phaseCylinder_exact,P.phaseWordMap_image] at hc
  have hL : P.phaseWordMap w 0 ≤ θ := hc.1
  have hU : θ < P.phaseWordMap w 0+P.phaseWordWidth w := hc.2
  change |θ-P.phaseWordMap w 0| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hL)]
  exact (by linarith only [hU] : θ-P.phaseWordMap w 0≤P.phaseWordWidth w).trans
    (hlen ▸ P.phaseWordWidth_le_ratio w)

end Params

namespace Strips

variable (B : Strips)

/-- One finite forward word describes both coordinates near the middle
of its observation window: reverse its first half to read the stable
past and retain its second half in forward order for the phase. -/
def windowRepresentative (m : ℕ) (w : List Bool) : ℝ × ℝ :=
  (B.mapWord (w.take m).reverse 0, B.param.phaseWordMap (w.drop m) 0)

theorem windowRepresentative_mem (m : ℕ) (w : List Bool) :
    B.windowRepresentative m w ∈ trap :=
  ⟨B.mapWord_normalized (by simp) _,B.param.phaseWordMap_mem _ (by simp)⟩

theorem windowRepresentative_halves (m : ℕ) (x : Address) (n : ℕ) :
    B.windowRepresentative m (prefixWord (m+m) (tailAddress n x)) =
      (B.mapWord (prefixWord m (tailAddress n x)).reverse 0,
       B.param.phaseWordMap (prefixWord m (tailAddress (n+m) x)) 0) := by
  have ht : tailAddress m (tailAddress n x) = tailAddress (n+m) x := by
    funext i
    change x (n+(m+i)) = x (n+m+i)
    rw [Nat.add_assoc]
  rw [prefixWord_append,ht]
  unfold windowRepresentative
  have hlen := prefixWord_length m (tailAddress n x)
  rw [List.take_left' hlen,List.drop_left' hlen]

theorem orbit_window_error (a : Address) {θ : ℝ} (hθ : θ ∈ Ico (0:ℝ) 1) (m n : ℕ) :
    dist ((B.chartStep^[n+m]) (B.stableCode a,θ))
      (B.windowRepresentative m (prefixWord (m+m) (tailAddress n (B.param.phaseAddress θ)))) ≤
      max (B.ratio^m) (B.param.phaseRatio^m) := by
  rw [B.chart_iterate_coded,B.windowRepresentative_halves,Prod.dist_eq]
  apply max_le
  · simp only [Real.dist_eq]
    have h := B.stable_prefix_error (pastAfter a (B.param.phaseAddress θ) (n+m)) m
    rw [pastAfter_prefix] at h
    exact h.trans (le_max_left _ _)
  · simp only [Real.dist_eq]
    have h := B.param.phase_prefix_error (B.param.phase_iterate_mem (n+m) hθ) m
    rw [B.param.phase_iterate_address] at h
    exact h.trans (le_max_right _ _)

#print axioms Strips.orbit_window_error

end Strips
end
end FOY
