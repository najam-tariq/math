import NT.QuantumInformation.LocalRanks.SpecialUnitaryDiffusion
import NT.QuantumInformation.LocalRanks.SpecialUnitaryLogSobolev

open Filter Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "G" => MatSU J
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "nuSU" => specialUnitaryHaar J
local notation "slab" => fun a b : ℝ => Set.prod (Set.Icc a b) (Set.univ : Set G)

private theorem continuous_slice {A : ℝ → G → ℝ} {a b t : ℝ}
    (hA : ContinuousOn (Function.uncurry A) (slab a b)) (ht : t ∈ Icc a b) :
    Continuous (A t) := by
  apply continuousOn_univ.mp
  exact hA.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => ⟨ht,hu⟩

private theorem slice_integrable {A : ℝ → G → ℝ} {a b t : ℝ}
    (hA : ContinuousOn (Function.uncurry A) (slab a b)) (ht : t ∈ Icc a b) :
    Integrable (A t) nuSU :=
  (continuous_slice hA ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem suIntegral_hasDerivAt_slab {A B : ℝ → G → ℝ} {a b t : ℝ}
    (ha : a < t) (hb : t < b) (hA : ContinuousOn (Function.uncurry A) (slab a b))
    (hB : ContinuousOn (Function.uncurry B) (slab a b))
    (hAB : ∀ s ∈ Icc a b, ∀ u, HasDerivAt (fun r => A r u) (B s u) s) :
    HasDerivAt (fun r => ∫ u, A r u ∂nuSU) (∫ u, B t u ∂nuSU) t := by
  have hn : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Icc a b := Icc_mem_nhds ha hb
  have ht : t ∈ Icc a b := ⟨ha.le,hb.le⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ : Set G))).exists_bound_of_continuousOn hB
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := nuSU)
    (F := A) (F' := B) (bound := fun _ => C) hn
    (hn.mono fun _ hs => (continuous_slice hA hs).aestronglyMeasurable)
    (slice_integrable hA ht) (continuous_slice hB ht).aestronglyMeasurable
    (Eventually.of_forall fun u s hs => hC (s,u) ⟨hs,mem_univ u⟩)
    (integrable_const C) (Eventually.of_forall fun u s hs => hAB s hs u)).2

/-- If the derivative of a regular family has zero Haar mean at every time,
its Haar mean is constant. -/
theorem suIntegral_mass_constant {u v : ℝ → G → ℝ}
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ t U, HasDerivAt (fun r => u r U) (v t U) t)
    (hv0 : ∀ t, (∫ U, v t U ∂nuSU) = 0) (t : ℝ) :
    (∫ U, u t U ∂nuSU) = ∫ U, u 0 U ∂nuSU := by
  let m := fun s => ∫ U, u s U ∂nuSU
  have hm (s : ℝ) : HasDerivAt m 0 s := by
    have h := suIntegral_hasDerivAt_slab (A := u) (B := v) (a := s - 1) (b := s + 1)
      (t := s) (by linarith) (by linarith) hu.continuousOn hv.continuousOn (fun r _ U => hd r U)
    rw [hv0 s] at h
    exact h
  exact is_const_of_deriv_eq_zero (f := m) (fun s => (hm s).differentiableAt) (fun s => (hm s).deriv) t 0

/-- A positive time-dependent density satisfying the heat equation at the
specified time has the exact entropy derivative for this Haar-generator pair.
The time solution and its convergence are separate from this identity. -/
theorem suHeat_entropy_hasDerivAt (E : ι → S) {u v : ℝ → G → ℝ}
    {a b t : ℝ} (ha : a < t) (hb : t < b)
    (hu : ContinuousOn (Function.uncurry u) (slab a b))
    (hv : ContinuousOn (Function.uncurry v) (slab a b))
    (hd : ∀ s ∈ Icc a b, ∀ U, HasDerivAt (fun r => u r U) (v s U) s)
    (hp : ∀ s ∈ Icc a b, ∀ U, 0 < u s U)
    {f : M → ℝ} (hf : ContDiff ℝ ∞ f)
    (hU : u t = f ∘ specialUnitaryMatrix) (hV : v t = suLaplace E f ∘ specialUnitaryMatrix) :
    HasDerivAt (fun s => testEntropy nuSU (u s))
      (-(∫ U, suEnergy E f f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U) ∂nuSU)) t := by
  have ht : t ∈ Icc a b := ⟨ha.le,hb.le⟩
  let mass : ℝ → ℝ := fun s => ∫ U, u s U ∂nuSU
  have hm : HasDerivAt mass 0 t := by
    have hd' := suIntegral_hasDerivAt_slab ha hb hu hv hd
    rw [hV, Function.comp_def, suLaplace_integral_zero E hf] at hd'
    exact hd'
  have hsupp : Function.support (u t) = Set.univ := by
    exact Set.eq_univ_of_forall (fun U => (hp t ht U).ne')
  have hmp : 0 < mass t := by
    change 0 < ∫ U, u t U ∂nuSU
    rw [integral_pos_iff_support_of_nonneg (fun U => (hp t ht U).le) (slice_integrable hu ht),
      hsupp, measure_univ]
    exact zero_lt_one
  let A : ℝ → G → ℝ := fun s U => u s U * Real.log (u s U)
  let B : ℝ → G → ℝ := fun s U => Real.log (u s U) * v s U + v s U
  have hl : ContinuousOn (fun p : ℝ × G => Real.log (u p.1 p.2)) (slab a b) :=
    hu.log (fun p hp' => (hp p.1 hp'.1 p.2).ne')
  have hA : ContinuousOn (Function.uncurry A) (slab a b) := hu.mul hl
  have hB : ContinuousOn (Function.uncurry B) (slab a b) := (hl.mul hv).add hv
  have hAB (s) (hs : s ∈ Icc a b) (U : G) : HasDerivAt (fun r => A r U) (B s U) s := by
    have hne := (hp s hs U).ne'
    have hh := (hd s hs U).mul ((hd s hs U).log hne)
    convert hh using 1
    change Real.log (u s U) * v s U + v s U =
      v s U * Real.log (u s U) + u s U * (v s U / u s U)
    field_simp
  have hraw := suIntegral_hasDerivAt_slab ha hb hA hB hAB
  have hprod : HasDerivAt (fun s => Real.log (mass s) * mass s) 0 t := by
    simpa using (hm.log hmp.ne').mul hm
  have hp' (U : G) : 0 < f (specialUnitaryMatrix U) := by
    have h := hp t ht U
    rwa [hU] at h
  have hi₁ : Integrable (fun U => Real.log (u t U) * v t U) nuSU :=
    slice_integrable (A := fun s U => Real.log (u s U) * v s U) (hl.mul hv) ht
  have hBint : ∫ U, B t U ∂nuSU =
      -(∫ U, suEnergy E f f (specialUnitaryMatrix U) / f (specialUnitaryMatrix U) ∂nuSU) := by
    change (∫ U, Real.log (u t U) * v t U + v t U ∂nuSU) = _
    rw [integral_add hi₁ (slice_integrable hv ht), hU, hV]
    simp only [Function.comp_apply]
    rw [suLaplace_integral_zero E hf, add_zero, suLaplace_integral_log E hf hp']
  have he := hraw.sub hprod
  rw [hBint, sub_zero] at he
  exact he

#print axioms suHeat_entropy_hasDerivAt

end
end SeparableVolume
