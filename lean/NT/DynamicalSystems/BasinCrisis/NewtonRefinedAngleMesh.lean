import NT.DynamicalSystems.BasinCrisis.NewtonFiveStripMesh

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Subdivide one active gap while retaining both original work
widths, for comparisons that use intermediate Cauchy strips. -/
def newtonFiveSubwork (s w : ℝ) (i k m l : ℕ) : ℝ :=
  newtonFiveWork s w i k-((l:ℝ)/m)*(newtonFiveWork s w i k-newtonFiveWork s w i (k+1))

@[simp] theorem newtonFiveSubwork_zero (s w : ℝ) (i k m : ℕ) :
    newtonFiveSubwork s w i k m 0 = newtonFiveWork s w i k := by
  simp [newtonFiveSubwork]

theorem newtonFiveSubwork_end (s w : ℝ) (i k : ℕ) {m : ℕ} (hm : 0 < m) :
    newtonFiveSubwork s w i k m m = newtonFiveWork s w i (k+1) := by
  unfold newtonFiveSubwork
  rw [div_self (by exact_mod_cast hm.ne'),one_mul]
  ring

theorem newtonFiveSubwork_gap (s w : ℝ) (i k m l : ℕ) :
    newtonFiveSubwork s w i k m l-newtonFiveSubwork s w i k m (l+1) =
      (newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/m := by
  unfold newtonFiveSubwork
  rw [Nat.cast_add,Nat.cast_one]
  ring

theorem newtonFiveSubwork_lt {s w : ℝ} (hw : 0 < w) (i k l : ℕ) {m : ℕ} (hm : 0 < m) :
    newtonFiveSubwork s w i k m (l+1) < newtonFiveSubwork s w i k m l := by
  apply sub_pos.mp
  rw [newtonFiveSubwork_gap]
  exact div_pos (sub_pos.mpr (newtonFiveWork_lt hw i k)) (by exact_mod_cast hm)

theorem newtonFiveSubwork_inside {s w : ℝ} (hw : 0 < w) (i k : ℕ) {m l : ℕ}
    (hl : l ≤ m) :
    newtonFiveWork s w i (k+1) ≤ newtonFiveSubwork s w i k m l ∧
      newtonFiveSubwork s w i k m l ≤ newtonFiveWork s w i k := by
  unfold newtonFiveSubwork
  have hgap := (sub_pos.mpr (newtonFiveWork_lt (s:=s) hw i k)).le
  have hm₀ : (0:ℝ) ≤ m := by positivity
  have hl₀ : (0:ℝ) ≤ l := by positivity
  have hf : (l:ℝ)/m ≤ 1 := by
    by_cases hm : m = 0
    · simp [hm]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).2 (by exact_mod_cast hl)
  exact ⟨by linarith [mul_le_of_le_one_left hgap hf],
    sub_le_self _ (mul_nonneg (div_nonneg hl₀ hm₀) hgap)⟩

/-- Every refined Cauchy gap costs exactly the subdivision count
times the original inverse gap. -/
theorem newtonFiveSubwork_cauchy_cost {s w : ℝ} (hw : 0 < w) (i k l : ℕ) {m : ℕ} (hm : 0 < m) :
    1/((newtonFiveSubwork s w i k m l-newtonFiveSubwork s w i k m (l+1))/2) =
      (m:ℝ)*(1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2)) := by
  rw [newtonFiveSubwork_gap]
  have h : newtonFiveWork s w i k-newtonFiveWork s w i (k+1) ≠ 0 :=
    (sub_pos.mpr (newtonFiveWork_lt hw i k)).ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

/-- Each refined cohomology gap carries the corresponding fixed
power of the subdivision count. -/
theorem newtonFiveSubwork_cohomology_cost {s w : ℝ} (hw : 0 < w) (i k l p : ℕ) {m : ℕ}
    (hm : 0 < m) (γ : ℝ) :
    newtonGapCost (newtonFiveSubwork s w i k m l) (newtonFiveSubwork s w i k m (l+1)) p γ =
      (m:ℝ)^(p+1)*newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) p γ := by
  unfold newtonGapCost
  rw [newtonFiveSubwork_gap,div_pow]
  have h : newtonFiveWork s w i k-newtonFiveWork s w i (k+1) ≠ 0 :=
    (sub_pos.mpr (newtonFiveWork_lt hw i k)).ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

#print axioms newtonFiveSubwork_inside
#print axioms newtonFiveSubwork_cauchy_cost
#print axioms newtonFiveSubwork_cohomology_cost

end
end CoupledNewtonData
end BasinCrisis
