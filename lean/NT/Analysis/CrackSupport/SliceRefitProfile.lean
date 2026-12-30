import NT.Analysis.CrackSupport.CutListDistinct

open Set Filter MeasureTheory
open scoped Interval Topology BigOperators

namespace MumfordShah
noncomputable section

def wrapRefit (μ : ℝ) (j : ℕ) (last first : ℝ) : Piece :=
  neumannRefit μ last (first+testPeriod j) (liftedTrial j).f (liftedTrial j).continuous

def middleRefit (μ : ℝ) (j : ℕ) (a b : ℝ) : Piece :=
  neumannRefit μ a b (liftedTrial j).f (liftedTrial j).continuous

def uncutRefit (μ : ℝ) (j : ℕ) : Piece :=
  twistedRefit μ (testLeft j) (testRight j) (testTwist j) baseDatum baseDatum_continuous_refit

/-- On the fundamental interval the initial piece is the translated part of
the cyclic wrap refit. The endpoints at genuine cuts carry no energy. -/
def cutRefitValue (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) (x : ℝ) : ℝ :=
  if x < c 0 then (wrapRefit μ j (c (Fin.last n)) (c 0)).f (x+testPeriod j)-testTwist j
  else if c (Fin.last n) < x then (wrapRefit μ j (c (Fin.last n)) (c 0)).f x
  else ∑ i : Fin n, (Ioo (c i.castSucc) (c i.succ)).indicator (middleRefit μ j (c i.castSucc) (c i.succ)).f x

def stripTrialRefit (μ : ℝ) (j : ℕ) (p : StripTrialChoice j) : ℝ → ℝ :=
  match p with
  | none => (uncutRefit μ j).f
  | some ⟨n,⟨c,_⟩⟩ => cutRefitValue μ j n c

theorem cutRefitValue_measurable (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) :
    Measurable (cutRefitValue μ j n c) := by
  classical
  unfold cutRefitValue
  apply Measurable.ite measurableSet_Iio
  · exact ((wrapRefit μ j _ _).continuous.measurable.comp (measurable_id.add measurable_const)).sub measurable_const
  apply Measurable.ite measurableSet_Ioi
  · exact (wrapRefit μ j _ _).continuous.measurable
  exact Finset.measurable_sum _ fun i _ =>
    (middleRefit μ j (c i.castSucc) (c i.succ)).continuous.measurable.indicator measurableSet_Ioo

theorem cutRefitValue_left (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) {x : ℝ}
    (hx : x < c 0) :
    cutRefitValue μ j n c x = (wrapRefit μ j (c (Fin.last n)) (c 0)).f (x+testPeriod j)-testTwist j :=
  if_pos hx

theorem cutRefitValue_right (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : Monotone c) {x : ℝ} (hx : c (Fin.last n) < x) :
    cutRefitValue μ j n c x = (wrapRefit μ j (c (Fin.last n)) (c 0)).f x := by
  have h₀ := hc (Fin.zero_le (Fin.last n))
  simp only [cutRefitValue,if_neg (not_lt_of_ge (h₀.trans hx.le)),if_pos hx]

theorem cutRefitValue_middle (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : Monotone c) (i : Fin n) {x : ℝ} (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
    cutRefitValue μ j n c x = (middleRefit μ j (c i.castSucc) (c i.succ)).f x := by
  classical
  have h₀ := hc (Fin.zero_le i.castSucc)
  have h₁ := hc (Fin.le_last i.succ)
  simp only [cutRefitValue,if_neg (not_lt_of_ge (h₀.trans hx.1.le)),if_neg (not_lt_of_ge (hx.2.le.trans h₁))]
  rw [Finset.sum_eq_single i,indicator_of_mem hx]
  · intro k _ hne
    apply indicator_of_notMem
    intro hk
    rcases lt_or_gt_of_ne hne with h|h
    · have hk' : k.succ ≤ i.castSucc := by
        simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h ⊢
        omega
      exact (not_lt_of_ge ((hc hk').trans hx.1.le)) hk.2
    · have hk' : i.succ ≤ k.castSucc := by
        simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at h ⊢
        omega
      exact (not_lt_of_ge (hx.2.le.trans (hc hk'))) hk.1
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem stripTrialRefit_measurable (μ : ℝ) (j : ℕ) (p : StripTrialChoice j) :
    Measurable (stripTrialRefit μ j p) := by
  rcases p with _|⟨n,⟨c,_⟩⟩
  · exact (uncutRefit μ j).continuous.measurable
  · exact cutRefitValue_measurable μ j n c

theorem middleRefit_slope_bounds {μ a b : ℝ} (hμ : 0<μ) (hab : a<b) (j : ℕ) :
    ∀ x ∈ Icc a b, 0 ≤ (middleRefit μ j a b).d x ∧ (middleRefit μ j a b).d x ≤ 2 := by
  let G := liftedTrial j
  exact fitted_slope_bounds hab hμ (by norm_num) (neumannRefit_fitted μ a b G.continuous)
    (fun x _ => G.derivative x)
    (fun x _ => ⟨(liftedSlope_bounds j x).1.le,(liftedSlope_bounds j x).2.le⟩)
    (Or.inl (neumannRefit_endpoints hμ hab G.continuous))

theorem wrapRefit_slope_bounds {μ a b : ℝ} (hμ : 0<μ) (j : ℕ) (hab : a < b+testPeriod j) :
    ∀ x ∈ Icc a (b+testPeriod j), 0 ≤ (wrapRefit μ j a b).d x ∧ (wrapRefit μ j a b).d x ≤ 2 :=
  middleRefit_slope_bounds hμ hab j

/-- On every intact component between listed cuts the derivative of the
global profile is exactly the derivative of the corresponding segment. -/
theorem cutRefitValue_middle_derivative (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : Monotone c) (i : Fin n) {x : ℝ} (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
    HasDerivAt (cutRefitValue μ j n c) ((middleRefit μ j (c i.castSucc) (c i.succ)).d x) x := by
  apply ((middleRefit μ j (c i.castSucc) (c i.succ)).derivative x).congr_of_eventuallyEq
  have hn : ∀ᶠ t in 𝓝 x, t ∈ Ioo (c i.castSucc) (c i.succ) := isOpen_Ioo.mem_nhds hx
  exact hn.mono fun t ht => cutRefitValue_middle μ j n c hc i ht

theorem cutRefitValue_left_derivative (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ) {x : ℝ}
    (hx : x < c 0) :
    HasDerivAt (cutRefitValue μ j n c) ((wrapRefit μ j (c (Fin.last n)) (c 0)).d (x+testPeriod j)) x := by
  let u := wrapRefit μ j (c (Fin.last n)) (c 0)
  have h := ((u.derivative (x+testPeriod j)).comp x ((hasDerivAt_id x).add_const (testPeriod j))).sub_const (testTwist j)
  have h' : HasDerivAt (fun t => u.f (t+testPeriod j)-testTwist j) (u.d (x+testPeriod j)) x := by
    simpa only [Function.comp_def,mul_one] using h
  have hn : ∀ᶠ t in 𝓝 x, t < c 0 := Iio_mem_nhds hx
  exact h'.congr_of_eventuallyEq (hn.mono fun _ ht => cutRefitValue_left μ j n c ht)

theorem cutRefitValue_right_derivative (μ : ℝ) (j n : ℕ) (c : Fin (n+1) → ℝ)
    (hc : Monotone c) {x : ℝ} (hx : c (Fin.last n) < x) :
    HasDerivAt (cutRefitValue μ j n c) ((wrapRefit μ j (c (Fin.last n)) (c 0)).d x) x := by
  have hn : ∀ᶠ t in 𝓝 x, c (Fin.last n)<t := Ioi_mem_nhds hx
  exact ((wrapRefit μ j (c (Fin.last n)) (c 0)).derivative x).congr_of_eventuallyEq
    (hn.mono fun _ ht => cutRefitValue_right μ j n c hc ht)

#print axioms middleRefit_slope_bounds
#print axioms cutRefitValue_middle_derivative
#print axioms cutRefitValue_left_derivative
#print axioms cutRefitValue_right_derivative
#print axioms cutRefitValue_middle

end
end MumfordShah
