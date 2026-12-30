import NT.DynamicalSystems.BasinCrisis.NewtonSampledUpdate

namespace BasinCrisis

open Set Metric Function
noncomputable section

private theorem newton_phase_rectangle_compact (s : ℝ) :
    IsCompact {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ s} := by
  let U : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ s}
  have hU : IsClosed U := (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const))
  apply (isCompact_closedBall (0:ℂ) (1+s)).of_isClosed_subset hU
  intro z hz
  change 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ s at hz
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_nonneg hz.1]; exact hz.2.1) hz.2.2)

/-- A closed substrip bound for a continuous period-one function,
using one compact fundamental rectangle. Periodicity need only hold
on the wider strip. -/
theorem periodic_substrip_norm_bound {E : Type*} [NormedAddCommGroup E]
    {R s : ℝ} (hs : s < R) {f : ℂ → E} (hf : ContinuousOn f (fourierStrip R))
    (hp : ∀ z ∈ fourierStrip R, f (z+1)=f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |z.im| ≤ s → ‖f z‖ ≤ C := by
  classical
  let U : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ s}
  have hU : IsCompact U := newton_phase_rectangle_compact s
  have hUR : U ⊆ fourierStrip R := fun _ hz => hz.2.2.trans_lt hs
  obtain ⟨B,hB⟩ := hU.exists_bound_of_continuousOn (hf.mono hUR)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  let g := fun z : ℂ => if z ∈ fourierStrip R then f z else 0
  have hper : Periodic g 1 := by
    intro z
    by_cases hz : z ∈ fourierStrip R
    · have hz' : z+1 ∈ fourierStrip R := by simpa using strip_real_add_mem hz 1
      simp only [g,if_pos hz,if_pos hz']
      exact hp z hz
    · have hz' : z+1 ∉ fourierStrip R := by simpa [fourierStrip] using hz
      simp only [g,if_neg hz,if_neg hz']
  intro z hz
  let j := ⌊z.re⌋
  let w := z-(j:ℂ)
  have hwim : w.im = z.im := by simp [w]
  have hwre : w.re = z.re-(j:ℝ) := by simp [w]
  have hw : w ∈ U := by
    change 0 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ s
    rw [hwim,hwre]
    have h₁ := Int.floor_le z.re
    have h₂ := Int.lt_floor_add_one z.re
    change 0 ≤ z.re-(⌊z.re⌋:ℤ) ∧ z.re-(⌊z.re⌋:ℤ) ≤ 1 ∧ |z.im| ≤ s
    exact ⟨sub_nonneg.mpr h₁,(sub_le_iff_le_add).2 (by simpa only [add_comm] using h₂.le),hz⟩
  have hwR := hUR hw
  have hzR : z ∈ fourierStrip R := hz.trans_lt hs
  have he := hper.sub_zsmul_eq (x:=z) j
  have he' : g w = g z := by simpa only [zsmul_one] using he
  have heq : f w = f z := by simpa only [g,if_pos hwR,if_pos hzR] using he'
  rw [← heq]
  exact (hB _ hw).trans (le_max_left _ _)

/-- Periodic ambient jets along a wider lifted embedding give finite
uniform first and second derivative bounds on each inner strip. -/
theorem ambient_jet_substrip_bounds {R s : ℝ} (hs : s < R)
    (A : NewtonDeckAmbient) (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z, |z.im| ≤ s → ‖A.first (newtonLiftPath k μ ν z)‖ ≤ C₁) ∧
      (∀ z, |z.im| ≤ s → ‖A.second (newtonLiftPath k μ ν z)‖ ≤ C₂) := by
  have hc := (newtonLiftPath_differentiable k μ ν).continuousOn
  have h₁ := A.first_analytic.continuousOn.comp hc hpath
  have h₂ := A.second_analytic.continuousOn.comp hc hpath
  obtain ⟨C₁,hC₁,hb₁⟩ := periodic_substrip_norm_bound hs h₁ (fun z hz => by
    change A.first (newtonLiftPath k μ ν (z+1)) = _
    rw [newtonLiftPath_deck,A.first_deck (hpath hz)]
    rfl)
  obtain ⟨C₂,hC₂,hb₂⟩ := periodic_substrip_norm_bound hs h₂ (fun z hz => by
    change A.second (newtonLiftPath k μ ν (z+1)) = _
    rw [newtonLiftPath_deck,A.second_deck (hpath hz)]
    rfl)
  exact ⟨C₁,C₂,hC₁,hC₂,hb₁,hb₂⟩

/-- Construct an admissible inner path directly from an outer path
in the tube. The first and second derivative bounds come from an
actual compact phase rectangle. -/
def newtonInnerAdmissiblePath {R s : ℝ} (hs : s < R) (A : NewtonDeckAmbient)
    (k : NewtonAnalyticVector R) (μ ν : ℂ)
    (hpath : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) A.tube) :
    NewtonAdmissiblePath s := by
  let q := newtonAnalyticVectorRestrict hs.le k
  have he (z : fourierStrip s) : newtonLiftPath q μ ν z = newtonLiftPath k μ ν z := by
    unfold newtonLiftPath
    rw [CoupledNewtonData.newtonLiftEmbedding_restrict_value hs.le k z]
  have hq : MapsTo (newtonLiftPath q μ ν) (fourierStrip s) A.tube := by
    intro z hz
    rw [show newtonLiftPath q μ ν z = newtonLiftPath k μ ν z from he ⟨z,hz⟩]
    exact hpath (lt_trans hz hs)
  let ex := ambient_jet_substrip_bounds hs A k μ ν hpath
  let C₁ := ex.choose
  let C₂ := ex.choose_spec.choose
  have h₁ := ex.choose_spec.choose_spec.2.2.1
  have h₂ := ex.choose_spec.choose_spec.2.2.2
  -- Choose both bounds in the data; no sampling at unbounded phase
  -- is needed to obtain them.
  exact ⟨A,q,μ,ν,hq,C₁,C₂,fun z hz => by rw [he ⟨z,hz⟩]; exact h₁ z hz.le,
    fun z hz => by rw [he ⟨z,hz⟩]; exact h₂ z hz.le⟩

#print axioms periodic_substrip_norm_bound
#print axioms ambient_jet_substrip_bounds
#print axioms newtonInnerAdmissiblePath

end
end BasinCrisis
