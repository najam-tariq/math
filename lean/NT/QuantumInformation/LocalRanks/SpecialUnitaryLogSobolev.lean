import NT.QuantumInformation.LocalRanks.SpecialUnitaryConcentration
import NT.QuantumInformation.LocalRanks.SpectrumHaarBound

open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace SeparableVolume
noncomputable section

/-- Entropy of a nonnegative real test in its actual reference law. -/
def testEntropy {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (p : Ω→ℝ) : ℝ :=
  (∫ x,p x*Real.log (p x) ∂ν)-Real.log (∫ x,p x ∂ν)*(∫ x,p x ∂ν)

/-- Pointwise upper bound on local slope, using Hilbert--Schmidt
distances and the actual topology of the determinant-one group.
The ε slack expresses the upper-limit bound without introducing
a smoothness claim for the probe. -/
def LocalHsSlopeBound (J : Type*) [Fintype J] [DecidableEq J]
    (g S : MatSU J→ℝ) : Prop :=
  ∀ x ε, 0<ε → ∀ᶠ y in 𝓝 x,
    |g y-g x|≤(S x+ε)*hs ((specialUInto J y:Matrix J J ℂ)-(specialUInto J x:Matrix J J ℂ))

/-- The remaining measured log-Sobolev input, written in its
continuous slope-envelope form. The coefficient 12/r is sufficient
for the same corollary constant used in the archived application.
This is a named hypothesis, not a proved geometric inequality. -/
def SpecialUnitaryLogSobolev (J : Type*) [Fintype J] [DecidableEq J] : Prop :=
  ∀ g S : MatSU J→ℝ, Continuous g → Continuous S →
    (∀ x, 0≤S x) → LocalHsSlopeBound J g S →
      testEntropy (specialUnitaryHaar J) (fun x => (g x)^2)≤
        (12/(Fintype.card J:ℝ))*(∫ x,(S x)^2 ∂specialUnitaryHaar J)

private theorem exp_local_slope (z η : ℝ) (hη : 0<η) :
    ∀ᶠ y in 𝓝 z, |Real.exp y-Real.exp z|≤(Real.exp z+η)*|y-z| := by
  have ho := (Real.hasDerivAt_exp z).isLittleO.def hη
  filter_upwards [ho] with y hy
  have he : |Real.exp y-Real.exp z-(y-z)*Real.exp z|≤η*|y-z| := by
    simpa only [Real.norm_eq_abs,smul_eq_mul] using hy
  calc
    _ = |(Real.exp y-Real.exp z-(y-z)*Real.exp z)+(y-z)*Real.exp z| := by
      rw [sub_add_cancel]
    _ ≤ |Real.exp y-Real.exp z-(y-z)*Real.exp z|+|(y-z)*Real.exp z| := abs_add_le _ _
    _ ≤ η*|y-z|+|(y-z)*Real.exp z| := add_le_add_left he _
    _ = _ := by rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]; ring

/-- Apply the measured log-Sobolev input to exp(t f / 2), proving the
exact normalization for the exponential entropy inequality used
by the checked Herbst argument. -/
theorem specialUnitaryExpEntropy_of_logSobolev (J : Type*) [Fintype J] [DecidableEq J]
    (hLS : SpecialUnitaryLogSobolev J) : SpecialUnitaryExpEntropy J := by
  intro f hf L hL hlip t ht
  let a := t/2
  let g := fun x => Real.exp (a*f x)
  let S := fun x => (a*L)*Real.exp (a*f x)
  have ha : 0<a := by positivity
  have hAL : 0<a*L := mul_pos ha hL
  have hg : Continuous g := Real.continuous_exp.comp (continuous_const.mul hf)
  have hS : Continuous S := continuous_const.mul hg
  have hSnonneg (x : MatSU J) : 0≤S x := mul_nonneg hAL.le (Real.exp_pos _).le
  have hloc : LocalHsSlopeBound J g S := by
    intro x ε hε
    have hη : 0<ε/(a*L) := div_pos hε hAL
    have hcont : ContinuousAt (fun y => a*f y) x := (continuous_const.mul hf).continuousAt
    have he := hcont.tendsto.eventually (exp_local_slope (a*f x) (ε/(a*L)) hη)
    filter_upwards [he] with y hy
    let dist := hs ((specialUInto J y:Matrix J J ℂ)-(specialUInto J x:Matrix J J ℂ))
    have haLip : |a*f y-a*f x|≤a*(L*dist) := by
      rw [←mul_sub,abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (hlip y x) ha.le
    have hpos : 0≤Real.exp (a*f x)+ε/(a*L) := by positivity
    calc
      _ ≤ (Real.exp (a*f x)+ε/(a*L))*|a*f y-a*f x| := hy
      _ ≤ (Real.exp (a*f x)+ε/(a*L))*(a*(L*dist)) :=
        mul_le_mul_of_nonneg_left haLip hpos
      _ = _ := by
        change _=((a*L)*Real.exp (a*f x)+ε)*dist
        have hcancel := div_mul_cancel₀ ε hAL.ne'
        linear_combination dist * hcancel
  have hb := hLS g S hg hS hSnonneg hloc
  have hg2 : (fun x => (g x)^2) = fun x => Real.exp (t*f x) := by
    funext x
    change Real.exp (t/2*f x)^2=_
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hS2 (x) : (S x)^2=(a*L)^2*Real.exp (t*f x) := by
    rw [show (S x)^2 = (a*L)^2*(g x)^2 from mul_pow _ _ 2]
    rw [show (g x)^2=Real.exp (t*f x) from congrFun hg2 x]
  rw [hg2] at hb
  simp_rw [hS2] at hb
  rw [integral_const_mul] at hb
  rw [exponentialEntropy_eq]
  change testEntropy (specialUnitaryHaar J) (fun x => Real.exp (t*f x))≤_
  have hcoef : (12/(Fintype.card J:ℝ))*(a*L)^2 =
      (3*L^2/(Fintype.card J:ℝ))*t^2 := by
    dsimp only [a]
    ring
  rwa [←mul_assoc,hcoef] at hb

theorem finiteOrbitConcentration_of_special_logSobolev
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J], Nonempty J → SpecialUnitaryLogSobolev J) :
    FiniteOrbitConcentration :=
  finiteOrbitConcentration_of_special_entropy (fun J _ _ hJ =>
    specialUnitaryExpEntropy_of_logSobolev J (h J hJ))

/-- The geometric log-Sobolev theorem is needed only in ranks at
least two; the rank-one special-unitary group is covered directly. -/
theorem finiteOrbitConcentration_of_special_logSobolev_ge_two
    (h : ∀ (J : Type) [Fintype J] [DecidableEq J], 2 ≤ Fintype.card J →
      SpecialUnitaryLogSobolev J) : FiniteOrbitConcentration := by
  intro J _ _ hJ
  letI := hJ
  apply haarOrbitConcentration_of_special_entropy J
  by_cases hsize : 2 ≤ Fintype.card J
  · exact specialUnitaryExpEntropy_of_logSobolev J (h J hsize)
  · have hp : 0 < Fintype.card J := Fintype.card_pos
    exact specialUnitaryExpEntropy_card_one J (by omega)

#print axioms finiteOrbitConcentration_of_special_logSobolev_ge_two
#print axioms finiteOrbitConcentration_of_special_logSobolev
#print axioms specialUnitaryExpEntropy_of_logSobolev

end
end SeparableVolume
