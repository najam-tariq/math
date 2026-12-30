import NT.DynamicalSystems.BasinCrisis.SheetSecondChain
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases

namespace BasinCrisis

open Function Set
noncomputable section

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform bounds on the indicated jets, including order zero. -/
def UniformChartJets (f : E→F) (m : ℕ) (B : ℝ) : Prop :=
  ∀ x (j : ℕ), j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- A lift on a covering space may have bounded positive derivatives
even though its value is unbounded. -/
def UniformChartPositiveJets (f : E→F) (m : ℕ) (B : ℝ) : Prop :=
  ∀ x (j : ℕ), 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ B

theorem UniformChartJets.positive {f : E→F} {m : ℕ} {B : ℝ} (h : UniformChartJets f m B) :
    UniformChartPositiveJets f m B :=
  fun x j _ hj => h x j hj

private theorem chart_lipschitz_from_deriv {g : E→F} {B : ℝ}
    (hg : Differentiable ℝ g) (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B) (x y : E) :
    ‖g x-g y‖ ≤ B*‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hg p) (fun p _ => hB p) (mem_univ y) (mem_univ x)

theorem chart_jet_lipschitz {f : E→F} {B : ℝ} (hf : ContDiff ℝ 3 f)
    (hB : UniformChartPositiveJets f 3 B) :
    (∀ x y, ‖f x-f y‖ ≤ B*‖x-y‖) ∧
    (∀ x y, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ B*‖x-y‖) ∧
    (∀ x y, ‖sheetSecond f x-sheetSecond f y‖ ≤ B*‖x-y‖) := by
  have hdf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hddf : ContDiff ℝ 1 (sheetSecond f) := hdf.fderiv_right (by norm_num)
  refine ⟨chart_lipschitz_from_deriv (hf.differentiable (by norm_num)) (fun p => ?_),
    chart_lipschitz_from_deriv (hdf.differentiable (by norm_num)) (fun p => ?_),
    chart_lipschitz_from_deriv hddf.differentiable_one (fun p => ?_)⟩
  · simpa only [norm_iteratedFDeriv_one] using hB p 1 (by decide) (by decide)
  · have h := hB p 2 (by decide) (by decide)
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h
  · have h := hB p 3 (by decide) (by decide)
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h

theorem chart_second_sub {f g : E→F}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    sheetSecond (f-g) x = sheetSecond f x-sheetSecond g x := by
  unfold sheetSecond
  have hf0 := hf.differentiable (by norm_num)
  have hg0 := hg.differentiable (by norm_num)
  have he : fderiv ℝ (f-g) = fderiv ℝ f-fderiv ℝ g := by
    funext y
    exact fderiv_sub (hf0 y) (hg0 y)
  rw [he]
  exact fderiv_sub ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x)
    ((hg.fderiv_right (m:=1) (by norm_num)).differentiable_one x)

private theorem chart_shift_derivatives {a : E→E} (ha : ContDiff ℝ 2 a) (x : E) :
    fderiv ℝ (id+a) x = ContinuousLinearMap.id ℝ E+fderiv ℝ a x ∧
      sheetSecond (id+a) x=sheetSecond a x := by
  have h0 (x : E) : fderiv ℝ (id+a) x = ContinuousLinearMap.id ℝ E+fderiv ℝ a x := by
    rw [fderiv_add (differentiable_id x) (ha.differentiable (by norm_num) x),fderiv_id]
  refine ⟨h0 x,?_⟩
  unfold sheetSecond
  rw [show fderiv ℝ (id+a) = fun p => ContinuousLinearMap.id ℝ E+fderiv ℝ a p from funext h0,
    fderiv_const_add]

theorem chart_shift_positive_jets_at {a : E→E} {w : ℝ} (hw : w ≤ 1)
    (ha : ContDiff ℝ 2 a) (x : E) (hA : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j a x‖ ≤ w) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (id+a) x‖ ≤ 2 := by
  intro j hj hj'
  interval_cases j
  · rw [norm_iteratedFDeriv_one,(chart_shift_derivatives ha x).1]
    have h := hA 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h
    exact ((norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (h.trans hw))).trans (by norm_num)
  · rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    change ‖sheetSecond (id+a) x‖ ≤ _
    rw [(chart_shift_derivatives ha x).2]
    have h := hA 2 (by decide)
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    exact h.trans (hw.trans (by norm_num))

theorem chart_shift_positive_jets {a : E→E} {w : ℝ} (hw : w ≤ 1)
    (ha : ContDiff ℝ 2 a) (hA : UniformChartJets a 2 w) :
    UniformChartPositiveJets (id+a) 2 2 :=
  fun x => chart_shift_positive_jets_at hw ha x (hA x)

set_option maxHeartbeats 1700000 in
/-- Evaluate a (C^3) map at a small (C^2) shift of its input.
The (C^2) change is controlled even on a noncompact lift and
without any bound on the value of the map itself. -/
theorem chart_comp_shift_jet_error_at {f : E→F} {a : E→E} {B w : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hf : ContDiff ℝ 3 f) (hF : UniformChartPositiveJets f 3 B)
    (ha : ContDiff ℝ 2 a) (x : E) (hA : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j a x‖ ≤ w) :
    ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (f ∘ (id+a)-f) x‖ ≤ 5*B*w := by
  let J : E→E := id+a
  have hJ : ContDiff ℝ 2 J := contDiff_id.add ha
  have hF2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hd := hf.differentiable (by norm_num)
  have hdJ := hJ.differentiable (by norm_num)
  obtain ⟨hL,hL₁,hL₂⟩ := chart_jet_lipschitz hf hF
  intro j hj
  let D := fderiv ℝ f (J x)
  let D₀ := fderiv ℝ f x
  let DJ := fderiv ℝ J x
  let I := ContinuousLinearMap.id ℝ E
  let Bx := sheetSecond f (J x)
  let B₀ := sheetSecond f x
  let W := fderiv ℝ a x
  let Q := sheetSecond a x
  have hshift : ‖J x-x‖ ≤ w := by
    have h := hA 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h
    change ‖x+a x-x‖ ≤ w
    simpa only [add_sub_cancel_left] using h
  have hDb : ‖D‖ ≤ B := by simpa only [norm_iteratedFDeriv_one] using hF (J x) 1 (by decide) (by decide)
  have hBb : ‖Bx‖ ≤ B := by
    have h := hF (J x) 2 (by decide) (by decide)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  have hW : ‖W‖ ≤ w := by simpa only [norm_iteratedFDeriv_one] using hA 1 (by decide)
  have hQ : ‖Q‖ ≤ w := by
    have h := hA 2 (by decide)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  have hDJ : DJ=I+W := (chart_shift_derivatives ha x).1
  have hD₂J : sheetSecond J x=Q := (chart_shift_derivatives ha x).2
  have hDplus : ‖DJ‖ ≤ 2 := by
    rw [hDJ]
    exact ((norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hW.trans hw1))).trans (by norm_num)
  have hdiffD : ‖D-D₀‖ ≤ B*w := (hL₁ (J x) x).trans (mul_le_mul_of_nonneg_left hshift hB)
  have hdiffB : ‖Bx-B₀‖ ≤ B*w := (hL₂ (J x) x).trans (mul_le_mul_of_nonneg_left hshift hB)
  have hBw : 0 ≤ B*w := mul_nonneg hB hw
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact ((hL (J x) x).trans (mul_le_mul_of_nonneg_left hshift hB)).trans (by nlinarith)
  · rw [norm_iteratedFDeriv_one,fderiv_sub (hd.comp hdJ x) (hd x),fderiv_comp x (hd (J x)) (hdJ x)]
    change ‖D.comp DJ-D₀‖ ≤ _
    have hdadd : D.comp DJ-D₀=D.comp W+(D-D₀) := by
      ext u
      change D (DJ u)-D₀ u=D (W u)+(D u-D₀ u)
      rw [hDJ,ContinuousLinearMap.add_apply,map_add]
      change D (I u)+D (W u)-D₀ u=D (W u)+(D u-D₀ u)
      simp only [I,ContinuousLinearMap.id_apply]
      abel
    rw [hdadd]
    have he := (D.opNorm_comp_le W).trans (mul_le_mul hDb hW (norm_nonneg _) hB)
    exact ((norm_add_le _ _).trans (add_le_add he hdiffD)).trans (by nlinarith)
  · rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    change ‖sheetSecond (f ∘ J-f) x‖ ≤ _
    rw [chart_second_sub (hF2.comp hJ) hF2]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖sheetSecond (f∘J) x u v-B₀ u v‖ ≤ _
    rw [sheet_second_chain f J hF2 hJ,hD₂J]
    change ‖Bx (DJ u) (DJ v)+D (Q u v)-B₀ u v‖ ≤ _
    have expn : Bx (DJ u) (DJ v)+D (Q u v)-B₀ u v =
        Bx (W u) (DJ v)+Bx u (W v)+(Bx-B₀) u v+D (Q u v) := by
      have hu : DJ u=u+W u := by rw [hDJ]; rfl
      have hv : DJ v=v+W v := by rw [hDJ]; rfl
      have ha : Bx (DJ u) (DJ v) = Bx u (DJ v)+Bx (W u) (DJ v) := by
        rw [hu,map_add,ContinuousLinearMap.add_apply]
      have hb : Bx u (DJ v) = Bx u v+Bx u (W v) := by rw [hv,map_add]
      rw [ha,hb]
      simp only [ContinuousLinearMap.sub_apply]
      abel
    rw [expn]
    have bilinear (P : E →L[ℝ] E →L[ℝ] F) (u v : E) :
        ‖P u v‖ ≤ ‖P‖*‖u‖*‖v‖ :=
      ((P u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (P.le_opNorm u) (norm_nonneg _))
    have wbound (v : E) : ‖W v‖ ≤ w*‖v‖ :=
      (W.le_opNorm v).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
    have djbound (v : E) : ‖DJ v‖ ≤ 2*‖v‖ :=
      (DJ.le_opNorm v).trans (mul_le_mul_of_nonneg_right hDplus (norm_nonneg _))
    have h₁ : ‖Bx (W u) (DJ v)‖ ≤ (2*B*w)*‖u‖*‖v‖ := by
      apply (bilinear _ _ _).trans
      calc
        _ ≤ B*(w*‖u‖)*(2*‖v‖) :=
          mul_le_mul (mul_le_mul hBb (wbound u) (norm_nonneg _) hB) (djbound v)
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₂ : ‖Bx u (W v)‖ ≤ (B*w)*‖u‖*‖v‖ := by
      apply (bilinear _ _ _).trans
      calc
        _ ≤ B*‖u‖*(w*‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hBb (norm_nonneg _)) (wbound v)
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₃ : ‖(Bx-B₀) u v‖ ≤ (B*w)*‖u‖*‖v‖ :=
      (bilinear _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiffB (norm_nonneg _)) (norm_nonneg _))
    have h₄ : ‖D (Q u v)‖ ≤ (B*w)*‖u‖*‖v‖ := by
      apply (D.le_opNorm _).trans
      have hquv := (sheet_second_apply_bound a x u v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) (norm_nonneg _))
      exact (mul_le_mul hDb hquv (norm_nonneg _) hB).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)).trans_eq (by ring)

theorem chart_comp_shift_jet_error {f : E→F} {a : E→E} {B w : ℝ}
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hf : ContDiff ℝ 3 f) (hF : UniformChartPositiveJets f 3 B)
    (ha : ContDiff ℝ 2 a) (hA : UniformChartJets a 2 w) :
    UniformChartJets (f ∘ (id+a)-f) 2 (5*B*w) :=
  fun x => chart_comp_shift_jet_error_at hB hw hw1 hf hF ha x (hA x)

#print axioms chart_comp_shift_jet_error_at
#print axioms chart_comp_shift_jet_error

end
end BasinCrisis
