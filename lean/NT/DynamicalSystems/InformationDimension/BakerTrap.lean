import NT.DynamicalSystems.InformationDimension.PhaseDynamics
import NT.DynamicalSystems.InformationDimension.StableCode

open Set Filter Real MeasureTheory
open scoped Topology

namespace FOY
noncomputable section

def prependDigit (b : Bool) (a : Address) : Address
  | 0 => b
  | n+1 => a n

theorem tail_prependDigit (b : Bool) (a : Address) : tailAddress 1 (prependDigit b a) = a := by
  funext n
  change prependDigit b a (1+n) = a n
  rw [Nat.add_comm]
  rfl

namespace Strips

variable (B : Strips)

def trap : Set (ℝ × ℝ) := (Icc (0:ℝ) 1) ×ˢ (Ico (0:ℝ) 1)

def chartStep (z : ℝ × ℝ) : ℝ × ℝ :=
  let b := B.param.phaseBranch z.2
  (B.offset b+B.scale b*z.1, B.param.phaseAdvance z.2)

theorem chartStep_measurable : Measurable B.chartStep := by
  unfold chartStep
  have hf : Measurable (fun z : ℝ × ℝ => B.param.phaseBranch z.2) :=
    B.param.phaseBranch_measurable.comp measurable_snd
  have hs : Measurable B.scale := Measurable.of_discrete
  have ho : Measurable B.offset := Measurable.of_discrete
  exact ((ho.comp hf).add ((hs.comp hf).mul measurable_fst)).prodMk
    (B.param.phaseAdvance_measurable.comp measurable_snd)

theorem chartStep_mem {z : ℝ × ℝ} (hz : z ∈ trap) : B.chartStep z ∈ trap :=
  ⟨B.mapWord_normalized hz.1 [B.param.phaseBranch z.2], B.param.phaseAdvance_mem hz.2⟩

theorem chartStep_injOn : Set.InjOn B.chartStep trap := by
  intro u hu v hv he
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  have hb : B.param.phaseBranch u.2 = B.param.phaseBranch v.2 := by
    by_contra hne
    have hh := B.first_branch_gap hne hu.1 hv.1
    change B.gap ≤ |(B.chartStep u).1-(B.chartStep v).1| at hh
    rw [hfst,sub_self,abs_zero] at hh
    exact B.gap_pos.not_ge hh
  apply Prod.ext
  · change B.offset (B.param.phaseBranch u.2)+B.scale (B.param.phaseBranch u.2)*u.1 =
      B.offset (B.param.phaseBranch v.2)+B.scale (B.param.phaseBranch v.2)*v.1 at hfst
    rw [hb] at hfst
    exact mul_left_cancel₀ (B.scale_pos _).ne' (add_left_cancel hfst)
  · change B.param.phaseAdvance u.2 = B.param.phaseAdvance v.2 at hsnd
    rw [← B.param.phaseInsert_branch_advance u.2,hb,hsnd,B.param.phaseInsert_branch_advance]

theorem stableCode_prepend (b : Bool) (a : Address) :
    B.stableCode (prependDigit b a) = B.offset b+B.scale b*B.stableCode a := by
  rw [B.stableCode_decomp 1,tail_prependDigit]
  rfl

theorem chartStep_coding (a : Address) (θ : ℝ) :
    B.chartStep (B.stableCode a,θ) =
      (B.stableCode (prependDigit (B.param.phaseBranch θ) a), B.param.phaseAdvance θ) := by
  rw [B.stableCode_prepend]
  rfl

/-- Points with the same initial phase have the same expanding coordinate
at every time. Their stable coordinates approach each other uniformly
at the geometric contraction rate. -/
theorem chartStep_shadowing {u v : ℝ × ℝ} (h : u.2=v.2) (n : ℕ) :
    ((B.chartStep^[n]) u).2 = ((B.chartStep^[n]) v).2 ∧
      |((B.chartStep^[n]) u).1-((B.chartStep^[n]) v).1| ≤ B.ratio^n*|u.1-v.1| := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let x := (B.chartStep^[n]) u
    let y := (B.chartStep^[n]) v
    have hθ : x.2 = y.2 := ih.1
    let b := B.param.phaseBranch y.2
    refine ⟨by change B.param.phaseAdvance x.2 = B.param.phaseAdvance y.2; rw [hθ],?_⟩
    change |(B.offset (B.param.phaseBranch x.2)+B.scale (B.param.phaseBranch x.2)*x.1)-
       (B.offset b+B.scale b*y.1)| ≤ B.ratio^(n+1)*|u.1-v.1|
    rw [hθ]
    change |(B.offset b+B.scale b*x.1)-(B.offset b+B.scale b*y.1)| ≤ _
    rw [show (B.offset b+B.scale b*x.1)-(B.offset b+B.scale b*y.1) =
      B.scale b*(x.1-y.1) by ring,abs_mul,abs_of_pos (B.scale_pos b),pow_succ']
    exact (mul_le_mul_of_nonneg_right (B.scale_le_ratio b) (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 B.ratio_pos.le)

theorem chartStep_tendsto_stable_shadow {u v : ℝ × ℝ} (h : u.2=v.2) :
    Tendsto (fun n => |((B.chartStep^[n]) u).1-((B.chartStep^[n]) v).1|) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one B.ratio_pos.le B.ratio_lt_one).mul_const |u.1-v.1|
  simp only [zero_mul] at hh
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (B.chartStep_shadowing h n).2) hh

#print axioms chartStep_injOn
#print axioms chartStep_tendsto_stable_shadow

end Strips
end
end FOY
