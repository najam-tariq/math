import NT.DynamicalSystems.BasinCrisis.PhysicalSheetTangent

namespace BasinCrisis

open Function
open scoped BoundedContinuousFunction
noncomputable section

variable {L : PhysicalSheetInput→LiftState} {w τ : ℝ}

/-- The differential of subtracting the actual graph. -/
def PhysicalSmoothZeroSheet.push (S : PhysicalSmoothZeroSheet L w τ)
    (p v : PhysicalSheetInput) : PhysicalSheetInput :=
  fderiv ℝ (sheetZeroCoords S.graph) p v

theorem PhysicalSmoothZeroSheet.push_apply (S : PhysicalSmoothZeroSheet L w τ)
    (p v : PhysicalSheetInput) :
    S.push p v = (v.1,v.2-fderiv ℝ (S.graph : PhysicalSheetCenter→ℝ) p.1 v.1) := by
  let D := fderiv ℝ (S.graph : PhysicalSheetCenter→ℝ) p.1
  let F := ContinuousLinearMap.fst ℝ PhysicalSheetCenter ℝ
  let G := ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  have hd := (S.smooth.differentiable (by norm_num) p.1).hasFDerivAt
  have h := F.hasFDerivAt.prodMk (G.hasFDerivAt.sub (hd.comp p F.hasFDerivAt))
  have he : HasFDerivAt (sheetZeroCoords S.graph) (F.prod (G - D.comp F)) p := h
  exact congrArg (fun T : PhysicalSheetInput →L[ℝ] PhysicalSheetInput => T v) he.fderiv

theorem PhysicalSmoothZeroSheet.push_transverse_bound (S : PhysicalSmoothZeroSheet L w τ)
    (hτ : 0 ≤ τ) (p v : PhysicalSheetInput) :
    |(S.push p v).2| ≤ (1+τ)*‖v‖ := by
  let B : NNReal := ⟨τ,hτ⟩
  have hlip : LipschitzWith B (S.graph : PhysicalSheetCenter→ℝ) :=
    LipschitzWith.of_dist_le_mul fun z z' => by
      simpa only [Real.dist_eq] using S.small.2 z z'
  let D := fderiv ℝ (S.graph : PhysicalSheetCenter→ℝ) p.1
  have hD : ‖D‖ ≤ τ := norm_fderiv_le_of_lipschitz ℝ hlip
  have h₁ : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have h₂ : ‖v.2‖ ≤ ‖v‖ := le_max_right _ _
  rw [S.push_apply]
  change |v.2-D v.1| ≤ _
  calc
    _ ≤ |v.2| + |D v.1| := abs_sub _ _
    _ ≤ ‖v‖ + τ*‖v‖ := by
      simp only [← Real.norm_eq_abs]
      exact add_le_add h₂ ((D.le_opNorm v.1).trans (mul_le_mul hD h₁ (norm_nonneg _) hτ))
    _ = _ := by ring

/-- Conjugacy of the physical derivative under the exact graph chart. -/
theorem PhysicalSmoothZeroSheet.push_forward (S : PhysicalSmoothZeroSheet L w τ)
    (hL : ContDiff ℝ 3 L) (p v : PhysicalSheetInput) :
    S.push (physicalSheetMap L p) (fderiv ℝ (physicalSheetMap L) p v) =
      fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) S.graph)
        (sheetZeroCoords S.graph p) (S.push p v) := by
  let Z := sheetZeroCoords S.graph
  let T := sheetCoordinateMap (physicalSheetMap L) S.graph
  have hZ : Differentiable ℝ Z := by
    have h := S.smooth.differentiable (by norm_num)
    unfold Z sheetZeroCoords
    fun_prop
  have hF := (physicalSheetMap_contDiff hL).differentiable (by norm_num)
  have hT := (S.straightened hL).1.differentiable (by norm_num)
  have he : Z ∘ physicalSheetMap L = T ∘ Z := by
    funext p
    simp [Z,T,sheetCoordinateMap,sheetGraphCoords,sheetZeroCoords]
  have h₁ := ((hZ (physicalSheetMap L p)).hasFDerivAt.comp p (hF p).hasFDerivAt)
  have h₂ := ((hT (Z p)).hasFDerivAt.comp p (hZ p).hasFDerivAt)
  rw [he] at h₁
  exact congrArg (fun A : PhysicalSheetInput →L[ℝ] PhysicalSheetInput => A v) (h₁.unique h₂)

/-- A uniformly bounded lifted direction transported up to a tangent
error has zero transverse coordinate after subtracting the sheet.
The error need only be tangent to the sheet, with no bound on it. -/
theorem PhysicalSmoothZeroSheet.bounded_quotient_on_sheet (S : PhysicalSmoothZeroSheet L w τ)
    (hL : ContDiff ℝ 3 L) (hτ : 0 ≤ τ) (p v e : ℕ→PhysicalSheetInput) (C : ℝ)
    (hp : ∀ n, (p n).2 = S.graph (p n).1)
    (hstep : ∀ n, p (n+1) = physicalSheetMap L (p n))
    (hv : ∀ n, fderiv ℝ (physicalSheetMap L) (p n) (v n) = v (n+1) + e (n+1))
    (he : ∀ n, (S.push (p n) (e n)).2 = 0)
    (hB : ∀ n, ‖v n‖ ≤ C) :
    ∀ n, (S.push (p n) (v n)).2 = 0 := by
  apply S.bounded_transverse_orbit_tangent hL (fun n => (p n).1)
    (fun n => S.push (p n) (v n)) ((1+τ)*C)
  · intro n
    have h := S.push_forward hL (p n) (v n)
    rw [← hstep n,hv] at h
    have hz : sheetZeroCoords S.graph (p n) = ((p n).1,0) :=
      Prod.ext rfl (by change (p n).2 - S.graph (p n).1 = 0; rw [hp n,sub_self])
    rw [hz] at h
    have ha : S.push (p (n+1)) (v (n+1)+e (n+1)) =
        S.push (p (n+1)) (v (n+1)) + S.push (p (n+1)) (e (n+1)) :=
      map_add (fderiv ℝ (sheetZeroCoords S.graph) (p (n+1))) _ _
    rw [ha] at h
    have hs := congrArg Prod.snd h
    rw [Prod.snd_add,he,add_zero] at hs
    exact hs
  · intro n
    exact (S.push_transverse_bound hτ (p n) (v n)).trans
      (mul_le_mul_of_nonneg_left (hB n) (by linarith))

/-- Differentiating a real curve already on the sheet makes its
actual tangent vanish in the transverse chart. -/
theorem PhysicalSmoothZeroSheet.push_curve_tangent (S : PhysicalSmoothZeroSheet L w τ)
    {p : ℝ→PhysicalSheetInput} (hp : ∀ t, (p t).2 = S.graph (p t).1)
    {t : ℝ} {v : PhysicalSheetInput} (hd : HasDerivAt p v t) :
    (S.push (p t) v).2 = 0 := by
  have hZ : Differentiable ℝ (sheetZeroCoords S.graph) := by
    have h := S.smooth.differentiable (by norm_num)
    unfold sheetZeroCoords
    fun_prop
  let M := ContinuousLinearMap.snd ℝ PhysicalSheetCenter ℝ
  have h := M.hasFDerivAt.comp_hasDerivAt t (((hZ (p t)).hasFDerivAt).comp_hasDerivAt t hd)
  have e : (fun u => M (sheetZeroCoords S.graph (p u))) = fun _ : ℝ => (0:ℝ) := by
    funext u
    change (p u).2 - S.graph (p u).1 = 0
    rw [hp,sub_self]
  change HasDerivAt (fun u => M (sheetZeroCoords S.graph (p u))) (S.push (p t) v).2 t at h
  rw [e] at h
  exact h.unique (hasDerivAt_const t 0)

#print axioms PhysicalSmoothZeroSheet.push_forward
#print axioms PhysicalSmoothZeroSheet.bounded_quotient_on_sheet
#print axioms PhysicalSmoothZeroSheet.push_curve_tangent

end
end BasinCrisis
