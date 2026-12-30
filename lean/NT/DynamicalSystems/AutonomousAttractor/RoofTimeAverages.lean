import NT.DynamicalSystems.AutonomousAttractor.RoofForwardLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace AutonomousStrange.RoofClock

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (C : RoofClock X)

def passageIntegral (f : RoofSpace C→ℝ) (x : X) : ℝ :=
  ∫ t in (0:ℝ)..C.roof x, f (C.normalize (x,t))

def sectionPassageSum (f : RoofSpace C→ℝ) (x : X) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, C.passageIntegral f (C.iterate (j:ℤ) x)

def timeAverage (f : RoofSpace C→ℝ) (z : RoofSpace C) (t : ℝ) : ℝ :=
  (∫ s in (0:ℝ)..t, f (C.topologicalTime s z))/t

omit [TopologicalSpace X] in
theorem normalize_at_height (x : X) (n : ℤ) (s : ℝ) :
    C.normalize (x,C.height x n+s)=C.normalize (C.iterate n x,s) := by
  apply (C.normalize_eq_iff_branch _ _).2
  refine ⟨n,Prod.ext rfl ?_⟩
  change C.height x n+s+0-C.height x n=s
  ring

omit [TopologicalSpace X] in
theorem section_height_eq_sum (x : X) (n : ℕ) :
    C.height x (n:ℤ) = ∑ j ∈ Finset.range n, C.roof (C.iterate (j:ℤ) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,C.height_succ,Finset.sum_range_succ,ih]

theorem intervalIntegral_passage (f : RoofSpace C→ℝ) (x : X) (n : ℤ) :
    (∫ t in C.height x n..C.height x (n+1), f (C.normalize (x,t))) =
      C.passageIntegral f (C.iterate n x) := by
  rw [C.height_succ]
  have he := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ => f (C.normalize (x,t))) (a := 0) (b := C.roof (C.iterate n x)) (C.height x n)
  rw [zero_add,add_comm (C.roof _) (C.height x n)] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t _
  change f (C.normalize (x,t+C.height x n)) = f (C.normalize (C.iterate n x,t))
  rw [add_comm t,C.normalize_at_height]

omit [TopologicalSpace X] in
theorem abs_passageIntegral_le (f : RoofSpace C→ℝ) {A R : ℝ}
    (hBound : ∀ z, |f z|≤A) (hR : ∀ x, C.roof x≤R) (x : X) :
    |C.passageIntegral f x|≤A*R := by
  have hA : 0≤A := (abs_nonneg _).trans (hBound (C.normalize (x,0)))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := C.roof x)
    (f := fun t => f (C.normalize (x,t)))
    (fun v _ => by simpa only [Real.norm_eq_abs] using hBound (C.normalize (x,v)))
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg (C.lower_pos.le.trans (C.lower_le x))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hR x) hA)

/-- Integrating a bounded continuous observable over a passage gives
a bounded continuous section observable, even with a varying roof. -/
theorem continuous_passageIntegral [FirstCountableTopology X] (hC : TopologicalData C)
    (f : RoofSpace C→ℝ) (hf : Continuous f) {A : ℝ} (hBound : ∀ z, |f z|≤A) :
    Continuous (C.passageIntegral f) := by
  let g (x : X) (t : ℝ) := f (C.normalize (x,t*C.roof x))
  have hcg (x : X) : Continuous (g x) :=
    hf.comp (C.normalize_continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hcx (t : ℝ) : Continuous (fun x => g x t) :=
    hf.comp (C.normalize_continuous.comp (continuous_id.prodMk (continuous_const.mul hC.roof)))
  have he (x : X) : C.passageIntegral f x = C.roof x * (∫ t in (0:ℝ)..1, g x t) := by
    have h := intervalIntegral.smul_integral_comp_mul_right (f := fun t => f (C.normalize (x,t)))
      (a := (0:ℝ)) (b := 1) (C.roof x)
    rw [zero_mul,one_mul,smul_eq_mul] at h
    exact h.symm
  rw [show C.passageIntegral f = (fun x => C.roof x * (∫ t in (0:ℝ)..1, g x t)) from funext he]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  apply hC.roof.mul
  apply continuous_iff_continuousAt.2
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => A)
  · exact Eventually.of_forall fun y => (hcg y).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact hBound (C.normalize (y,t*C.roof y))
  · exact integrable_const A
  · exact Eventually.of_forall fun t => (hcx t).continuousAt

/-- The accumulated integral at an exact clock return is the sum of
integrals over the original section passages. -/
theorem integral_to_return (f : RoofSpace C→ℝ) (hf : Continuous f) (x : X) (n : ℕ) :
    (∫ t in (0:ℝ)..C.height x (n:ℤ), f (C.normalize (x,t))) = C.sectionPassageSum f x n := by
  have hcont : Continuous (fun t : ℝ => f (C.normalize (x,t))) :=
    hf.comp (C.normalize_continuous.comp (continuous_const.prodMk continuous_id))
  induction n with
  | zero => simp [sectionPassageSum]
  | succ n ih =>
    rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (C.height x (n:ℤ)))
      (hcont.intervalIntegrable (C.height x (n:ℤ)) (C.height x ((n:ℤ)+1))),
      ih,C.intervalIntegral_passage]
    exact (Finset.sum_range_succ _ _).symm

/-- Two incomplete passages cause only a bounded integral error: the
initial age and the final segment after the last completed return. -/
theorem timeIntegral_return_error (f : RoofSpace C→ℝ) (hf : Continuous f)
    {A R : ℝ} (hBound : ∀ z, |f z|≤A) (hR : ∀ x, C.roof x≤R)
    (z : RoofSpace C) (t : ℝ) (ht : 0 ≤ t) :
    let n := (C.indexAt z.val.1 (z.val.2+t)).toNat
    let H := C.height z.val.1 (n:ℤ)
    |(∫ v in (0:ℝ)..t, f (C.topologicalTime v z))-C.sectionPassageSum f z.val.1 n|≤2*A*R
      ∧ |H-t|≤R := by
  let x := z.val.1
  let s := z.val.2
  let n := (C.indexAt x (s+t)).toNat
  let H := C.height x (n:ℤ)
  let g (v : ℝ) := f (C.normalize (x,v))
  have hC : Continuous g := hf.comp (C.normalize_continuous.comp (continuous_const.prodMk continuous_id))
  have hs0 : 0 ≤ s := z.inRoof.1
  have hsR : s≤R := z.inRoof.2.le.trans (hR x)
  have hIdx : 0≤C.indexAt x (s+t) :=
    C.height_le_index x (n := 0) (by rw [C.height_zero]; exact add_nonneg hs0 ht)
  have hCast : (n:ℤ)=C.indexAt x (s+t) := Int.toNat_of_nonneg hIdx
  have hI := C.indexAt_spec x (s+t)
  rw [← hCast,C.height_succ] at hI
  have hlo : H ≤ s+t := hI.1
  have hhi : s+t-H ≤ R := by have h' := hR (C.iterate (n:ℤ) x); linarith only [hI.2,h']
  have hNorm : C.normalize (x,s)=z := RoofSpace.ext (C.move_zero z.val z.inRoof)
  have he :
      (∫ v in (0:ℝ)..t, f (C.topologicalTime v z)) = ∫ v in s..(s+t), g v := by
    rw [← hNorm]
    simp_rw [C.time_normalize]
    have hShift := intervalIntegral.integral_comp_add_right (f := g) (a := 0) (b := t) s
    rw [zero_add,add_comm t s] at hShift
    rw [← hShift]
    apply intervalIntegral.integral_congr
    intro v _
    change f (C.normalize (x,s+v))=f (C.normalize (x,v+s))
    rw [add_comm s v]
  have h₁ : (∫ v in (0:ℝ)..s, g v)+(∫ v in s..(s+t), g v)=∫ v in (0:ℝ)..(s+t), g v :=
    intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
  have h₂ : (∫ v in (0:ℝ)..H, g v)+(∫ v in H..(s+t), g v)=∫ v in (0:ℝ)..(s+t), g v :=
    intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
  have h₃ : (∫ v in (0:ℝ)..H, g v)=C.sectionPassageSum f x n := C.integral_to_return f hf x n
  have h0A : 0≤A := (abs_nonneg _).trans (hBound z)
  have hi : |∫ v in (0:ℝ)..s, g v|≤A*R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := s) (f := g) (fun v _ => by simpa only [Real.norm_eq_abs] using hBound (C.normalize (x,v)))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs0] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsR h0A)
  have hf' : |∫ v in H..(s+t), g v|≤A*R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := H) (b := s+t) (f := g) (fun v _ => by simpa only [Real.norm_eq_abs] using hBound (C.normalize (x,v)))
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlo)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hhi h0A)
  change |(∫ v in (0:ℝ)..t, f (C.topologicalTime v z))-C.sectionPassageSum f x n|≤2*A*R ∧ |H-t|≤R
  constructor
  · rw [he,show (∫ v in s..(s+t), g v)-C.sectionPassageSum f x n =
      (∫ v in H..(s+t), g v)-(∫ v in (0:ℝ)..s, g v) by linarith only [h₁,h₂,h₃]]
    exact (abs_sub _ _).trans (by linarith only [hi,hf'])
  · exact abs_le.mpr ⟨by linarith only [hhi,hs0],by linarith only [hlo,hsR]⟩

/-- A uniformly bounded error disappears when divided by elapsed time. -/
theorem bounded_error_div_time {e : ℝ→ℝ} {A : ℝ}
    (he : ∀ᶠ t in atTop, |e t|≤A) : Tendsto (fun t => e t/t) atTop (𝓝 0) := by
  have h (b : ℝ) : Tendsto (fun t : ℝ => b/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h (-A)) (h A)
  · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t h₁ h₂
    exact div_le_div_of_nonneg_right (abs_le.mp h₁).1 h₂.le
  · filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t h₁ h₂
    exact div_le_div_of_nonneg_right (abs_le.mp h₁).2 h₂.le

/-- The full continuous-time average is the quotient of the two
section averages, with no restriction to a subsequence of return times. -/
theorem timeAverage_tendsto_of_section (f : RoofSpace C→ℝ) (hf : Continuous f)
    {A R : ℝ} (hBound : ∀ z, |f z|≤A) (hR : ∀ x, C.roof x≤R) (z : RoofSpace C)
    {a m : ℝ} (hm : 0 < m)
    (hI : Tendsto (fun n : ℕ => C.sectionPassageSum f z.val.1 n/(n:ℝ)) atTop (𝓝 a))
    (hT : Tendsto (fun n : ℕ => C.height z.val.1 (n:ℤ)/(n:ℝ)) atTop (𝓝 m)) :
    Tendsto (C.timeAverage f z) atTop (𝓝 (a/m)) := by
  let n (t : ℝ) := (C.indexAt z.val.1 (z.val.2+t)).toNat
  let H (t : ℝ) := C.height z.val.1 (n t:ℤ)
  let S (t : ℝ) := C.sectionPassageSum f z.val.1 (n t)
  let e (t : ℝ) := (∫ v in (0:ℝ)..t, f (C.topologicalTime v z))-S t
  have hn : Tendsto n atTop atTop := C.time_index_nat_tendsto z.val.1 z.val.2
  have hE : ∀ᶠ t : ℝ in atTop, |e t|≤2*A*R ∧ |H t-t|≤R := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact C.timeIntegral_return_error f hf hBound hR z t ht
  have he := bounded_error_div_time (hE.mono fun _ h => h.1)
  have hr := bounded_error_div_time (hE.mono fun _ h => h.2)
  have hHt : Tendsto (fun t => H t/t) atTop (𝓝 1) := by
    have hh := hr.const_add (1:ℝ)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp
    ring
  have hS : Tendsto (fun t => S t/H t) atTop (𝓝 (a/m)) := by
    have hh := (hI.comp hn).div (hT.comp hn) hm.ne'
    apply hh.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop (0:ℕ))] with t ht
    change (S t/(n t:ℝ))/(H t/(n t:ℝ))=S t/H t
    rw [div_div_div_cancel_right₀ (by exact_mod_cast ht.ne')]
  have hLim := (hS.mul hHt).add he
  rw [mul_one,add_zero] at hLim
  apply hLim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hn.eventually (eventually_gt_atTop (0:ℕ))] with t ht hnt
  have hPos : 0 < H t :=
    (mul_pos (by exact_mod_cast hnt : (0:ℝ)<(n t:ℝ)) C.lower_pos).trans_le
      (by simpa only [Int.cast_natCast] using C.linear_le_height z.val.1 (Int.natCast_nonneg (n t)))
  unfold timeAverage
  change S t/H t*(H t/t)+e t/t=((∫ v in (0:ℝ)..t, f (C.topologicalTime v z)))/t
  dsimp [e]
  field_simp
  ring

#print axioms continuous_passageIntegral
#print axioms integral_to_return
#print axioms timeIntegral_return_error
#print axioms timeAverage_tendsto_of_section

end
end AutonomousStrange.RoofClock
