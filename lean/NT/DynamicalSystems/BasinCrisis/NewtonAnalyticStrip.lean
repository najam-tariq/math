import NT.DynamicalSystems.BasinCrisis.NewtonStrip

namespace BasinCrisis

noncomputable section

/-- The algebra of bounded holomorphic period-one data used by the
linear Newton step. Boundedness, holomorphy and periodicity are kept
through restriction and algebraic operations. -/
def newtonAnalyticStrip (s : ℝ) : Subalgebra ℂ (StripFunction s) where
  carrier := { f | StripHolomorphic f ∧ StripPeriodic f }
  mul_mem' := by
    rintro f g ⟨hf, hp⟩ ⟨hg, hq⟩
    refine ⟨stripHolomorphic_mul hf hg, fun z => ?_⟩
    simp only [BoundedContinuousFunction.mul_apply, hp z, hq z]
  add_mem' := by
    rintro f g ⟨hf, hp⟩ ⟨hg, hq⟩
    refine ⟨stripHolomorphic_add hf hg, fun z => ?_⟩
    simp only [BoundedContinuousFunction.add_apply, hp z, hq z]
  algebraMap_mem' c := by
    have he : algebraMap ℂ (StripFunction s) c = BoundedContinuousFunction.const (fourierStrip s) c := by
      ext z
      rw [BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]
      rfl
    rw [he]
    exact ⟨stripHolomorphic_const c, fun _ => rfl⟩

abbrev NewtonAnalytic (s : ℝ) := ↥(newtonAnalyticStrip s)

def newtonMean {s : ℝ} (hs : 0 < s) : NewtonAnalytic s →ₗ[ℂ] ℂ :=
  (stripMean hs).comp (newtonAnalyticStrip s).val.toLinearMap

def newtonRestrict {s R : ℝ} (h : s ≤ R) : NewtonAnalytic R →ₐ[ℂ] NewtonAnalytic s :=
  AlgHom.codRestrict ((stripRestrict h).comp (newtonAnalyticStrip R).val) _
    fun f => ⟨stripRestrict_holomorphic h f.property.1, stripRestrict_periodic h f.property.2⟩

theorem newtonRestrict_mean {s R : ℝ} (h : s ≤ R) (hs : 0 < s) (hR : 0 < R)
    (f : NewtonAnalytic R) : newtonMean hs (newtonRestrict h f) = newtonMean hR f := rfl

def newtonShiftAlg (s α : ℝ) : NewtonAnalytic s →ₐ[ℂ] NewtonAnalytic s where
  toFun f := ⟨stripShift α f.val, stripHolomorphic_comp_shift f.property.1,
    fun z => by
      change f.val (stripTranslation s α (stripTranslation s 1 z)) = f.val (stripTranslation s α z)
      rw [stripTranslation_comm, f.property.2 (stripTranslation s α z)]⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def newtonCohomology (s α : ℝ) : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s :=
  LinearMap.id - (newtonShiftAlg s α).toLinearMap

def newtonFast {s : ℝ} (α : ℝ) (Λ : NewtonAnalytic s) : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s :=
  LinearMap.mulLeft ℂ Λ - (newtonShiftAlg s α).toLinearMap

theorem newtonCohomology_one (s α : ℝ) : newtonCohomology s α 1 = 0 := by
  apply Subtype.ext
  exact stripCohomology_one s α

theorem newtonRestrict_cohomology {s R : ℝ} (h : s ≤ R) (α : ℝ) (f : NewtonAnalytic R) :
    newtonRestrict h (newtonCohomology R α f) =
      newtonCohomology s α (newtonRestrict h f) := rfl

theorem newtonRestrict_fast {s R : ℝ} (h : s ≤ R) (α : ℝ) (Λ f : NewtonAnalytic R) :
    newtonRestrict h (newtonFast α Λ f) =
      newtonFast α (newtonRestrict h Λ) (newtonRestrict h f) := rfl

theorem newton_analytic_fast_solve {s α : ℝ} (Λ f : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖) :
    ∃ u : NewtonAnalytic s, newtonFast α Λ u = f ∧ ‖u.val‖ ≤ (2/3) * ‖f.val‖ := by
  obtain ⟨u, hu, huniq⟩ := holomorphic_fast_strip_solve α Λ.val f.val hΛ Λ.property.1 f.property.1
  let v := stripShift 1 u
  have hv : ∀ z, Λ.val z * v z - v (stripTranslation s α z) = f.val z := by
    intro z
    have hh := hu.1 (stripTranslation s 1 z)
    rw [Λ.property.2 z, f.property.2 z, stripTranslation_comm s α 1 z] at hh
    exact hh
  have hp : StripPeriodic u := by
    exact fun z => congrArg (fun g : StripFunction s => g z)
      (huniq v ⟨hv, stripHolomorphic_comp_shift hu.2.1, (stripShift_norm_le 1 u).trans hu.2.2⟩)
  refine ⟨⟨u, hu.2.1, hp⟩, ?_, hu.2.2⟩
  apply Subtype.ext
  ext z
  exact hu.1 z

/-- The mean-free cohomological datum on a wide strip has an actual
periodic holomorphic solution on each narrower positive strip. -/
theorem newton_analytic_cohomology_solve {R s γ τ α : ℝ} (hs : 0 < s) (hsR : s < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (f : NewtonAnalytic R)
    (hf : newtonMean (hs.trans hsR) f = 0) :
    ∃ u : NewtonAnalytic s, newtonMean hs u = 0 ∧
      newtonCohomology s α u = newtonRestrict hsR.le f := by
  obtain ⟨p, hp⟩ := exists_nat_ge τ
  let r := (s + R) / 2
  let t := (r + R) / 2
  have hsr : s < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hrt : r < t := by dsimp [t]; linarith
  have htR : t < R := by dsimp [t]; linarith
  obtain ⟨u, hU, hpU, hm, he, _⟩ :=
    strip_cohomology_solve hs hsr hrt htR hγ hα hp f.val f.property.1 f.property.2 hf
  exact ⟨⟨u, hU, hpU⟩, hm, Subtype.ext he⟩

#print axioms newtonRestrict_cohomology
#print axioms newtonRestrict_fast
#print axioms newton_analytic_fast_solve
#print axioms newton_analytic_cohomology_solve

end
end BasinCrisis
