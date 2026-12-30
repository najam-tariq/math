import NT.QuantumInformation.LocalRanks.SpecialUnitaryPolynomialHeat
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Finset Matrix MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator ContDiff Topology

namespace SeparableVolume
noncomputable section

private theorem second_nonneg_of_global_min {f g : ℝ → ℝ} {k : ℝ}
    (hmin : ∀ s, f 0 ≤ f s) (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : HasDerivAt g k 0) : 0 ≤ k := by
  have hl : IsLocalMin f 0 := Eventually.of_forall hmin
  have hg0 : g 0 = 0 := hl.hasDerivAt_eq_zero (hf 0)
  by_contra! hk
  have ht : ∀ᶠ q in 𝓝[>] (0 : ℝ), q⁻¹ * g q < 0 := by
    simpa only [zero_add, hg0, sub_zero, smul_eq_mul] using
      hg.tendsto_slope_zero_right.eventually (Iio_mem_nhds hk)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhdsWithin_iff.mp ht
  have hanti : StrictAntiOn f (Icc 0 (δ/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      have hball : y ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
        linarith [hy.2]
      have hd := h ⟨hball, hy.1⟩
      rw [(hf y).deriv]
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hy.1.le) hn)) hd
  exact (not_lt_of_ge (hmin (δ/2)))
    (hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))

private theorem derivative_nonpos_at_time_min {f : ℝ → ℝ} {s t k : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hmin : ∀ q ∈ Icc 0 t, f s ≤ f q)
    (hd : HasDerivAt f k s) : k ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1)
  have hh : ∀ᶠ q in 𝓝 s, 0 < q := Ioi_mem_nhds hs
  have hnear : ∀ᶠ q in 𝓝[<] s, 0 < q := hh.filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, eventually_mem_nhdsWithin] with q hq hqs
  change q < s at hqs
  have h := hmin q ⟨hq.le, hqs.le.trans hst⟩
  rw [slope_def_module, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hqs.le)) (sub_nonneg.mpr h)

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]
local notation "G" => MatSU J
local notation "S" => specialUnitaryAlgebra J
local notation "M" => Matrix J J ℂ
local notation "C" => SUPolynomialCoeffs J
local notation "nuSU" => specialUnitaryHaar J

/-- At a spatial minimum on the literal special-unitary group, every squared
left-invariant derivative is nonnegative by the second derivative test on its orbit. -/
theorem suLaplace_nonneg_of_min (E : ι → S) {f : M → ℝ} (hf : ContDiff ℝ ∞ f)
    (U : G) (hmin : ∀ V : G, f (specialUnitaryMatrix U) ≤ f (specialUnitaryMatrix V)) :
    0 ≤ suLaplace E f (specialUnitaryMatrix U) := by
  apply Finset.sum_nonneg
  intro i _
  let X := E i
  have h₁ := suDerive_hasSUDeriv X ((contDiff_infty_iff_fderiv.mp hf).1)
  have h₂ := suDerive_hasSUDeriv X ((contDiff_infty_iff_fderiv.mp (suDerive_contDiff X hf)).1)
  apply second_nonneg_of_global_min (f := fun r => f (specialUnitaryMatrix (U * specialUnitaryExp X r)))
    (g := fun r => suDerive X f (specialUnitaryMatrix (U * specialUnitaryExp X r)))
  · intro r
    simpa only [specialUnitaryExp_zero, mul_one] using hmin (U * specialUnitaryExp X r)
  · exact fun r => h₁.at_time U r
  · exact h₂ U

/-- A maximum principle on the original compact group for any regular
solution of the actual sum of squares. A strict time barrier excludes a lower
minimum even when the minimum time is the right endpoint of the slab. -/
theorem suHeat_preserves_lowerBound (E : ι → S) {u : ℝ → M → ℝ}
    (hc : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hsmooth : ∀ s : ℝ, ContDiff ℝ ∞ (u s))
    (hder : ∀ (s : ℝ) (U : G), HasDerivAt (fun r => u r (specialUnitaryMatrix U))
      (suLaplace E (u s) (specialUnitaryMatrix U)) s)
    {m : ℝ} (hinit : ∀ U : G, m ≤ u 0 (specialUnitaryMatrix U)) :
    ∀ (t : ℝ), 0 ≤ t → ∀ U : G, m ≤ u t (specialUnitaryMatrix U) := by
  intro t ht U
  by_cases ht0 : t = 0
  · simpa [ht0] using hinit U
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_contra! hbad
  let ε : ℝ := (m - u t (specialUnitaryMatrix U)) / (2*t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  let w (p : ℝ × G) : ℝ := u p.1 (specialUnitaryMatrix p.2) + ε * p.1
  let K : Set (ℝ × G) := Icc 0 t ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hmem : (t,U) ∈ K := ⟨⟨ht,le_rfl⟩,mem_univ U⟩
  have hwc : Continuous w :=
    (hc.comp (continuous_fst.prodMk (specialUnitaryMatrix_continuous.comp continuous_snd))).add
      (continuous_const.mul continuous_fst)
  have hwt : w (t,U) < m := by
    change u t (specialUnitaryMatrix U) + ε * t < m
    have he : ε * t = (m - u t (specialUnitaryMatrix U))/2 := by
      dsimp [ε]
      field_simp
    linarith only [he,hbad]
  obtain ⟨⟨s,V⟩, hsV, hmin⟩ := hK.exists_isMinOn ⟨(t,U),hmem⟩ hwc.continuousOn
  have hs : s ∈ Icc 0 t := hsV.1
  have hwm : w (s,V) < m := (hmin hmem).trans_lt hwt
  have hspos : 0 < s := by
    by_contra! hn
    have he : s = 0 := le_antisymm hn hs.1
    rw [he] at hwm
    have hh : w (0,V) = u 0 (specialUnitaryMatrix V) := by simp [w]
    rw [hh] at hwm
    exact (not_lt_of_ge (hinit V)) hwm
  have hspace (W : G) : u s (specialUnitaryMatrix V) ≤ u s (specialUnitaryMatrix W) := by
    have h := hmin (show (s,W) ∈ K from ⟨hs,mem_univ W⟩)
    exact le_of_add_le_add_right h
  have hL := suLaplace_nonneg_of_min E (hsmooth s) V hspace
  have hw_der : HasDerivAt (fun r => w (r,V))
      (suLaplace E (u s) (specialUnitaryMatrix V) + ε) s := by
    have hh : HasDerivAt (fun r : ℝ => ε * r) ε s := by
      simpa only [mul_one] using (hasDerivAt_id s).const_mul ε
    exact (hder s V).add hh
  have hnonpos := derivative_nonpos_at_time_min hspos hs.2
    (fun q hq => hmin (show (q,V) ∈ K from ⟨hq,mem_univ V⟩)) hw_der
  linarith only [hnonpos,hL,hε]

attribute [local irreducible] suPolynomialHeat

/-- Every uniform lower bound of the polynomial initial data on the measured
group is preserved for all forward times. -/
theorem suPolynomialHeat_preserves_lowerBound (E : ι → S) {n : ℕ} (c : C n) {m : ℝ}
    (hinit : ∀ U : G, m ≤ suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    ∀ (t : ℝ), 0 ≤ t → ∀ U : G, m ≤
      suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) := by
  apply suHeat_preserves_lowerBound (J := J) (ι := ι) E
    (u := suPolynomialHeat (J := J) (ι := ι) (n := n) E c)
    (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c)
    (suPolynomialHeat_contDiff (J := J) (ι := ι) (n := n) E c)
    (fun s U => suPolynomialHeat_hasDerivAt (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U))
  simpa only [suPolynomialHeat_zero] using hinit

/-- Strictly positive polynomial data have a single positive lower bound
at every point of the original group and all nonnegative times. -/
theorem suPolynomialHeat_pos (E : ι → S) {n : ℕ} (c : C n)
    (hinit : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ t → ∀ U : G, m ≤
      suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) := by
  have hc := (suPolynomialEval_contDiff (J := J) (n := n) c).continuous.comp
    (specialUnitaryMatrix_continuous (J := J))
  obtain ⟨V : G, _, hV⟩ := isCompact_univ.exists_isMinOn ⟨1, mem_univ 1⟩ hc.continuousOn
  refine ⟨_,hinit V,suPolynomialHeat_preserves_lowerBound (J := J) (ι := ι) E c ?_⟩
  exact fun U => hV (mem_univ U)

theorem suExists_positive_slab {u : ℝ → G → ℝ} {t : ℝ}
    (hc : Continuous (Function.uncurry u)) (hpos : ∀ U, 0 < u t U) :
    ∃ δ > 0, ∀ s ∈ Icc (t-δ) (t+δ), ∀ U, 0 < u s U := by
  let P : Set (ℝ × G) := Function.uncurry u ⁻¹' Ioi 0
  have ho : IsOpen P := isOpen_Ioi.preimage hc
  have hp : ({t} : Set ℝ) ×ˢ (univ : Set G) ⊆ P := by
    rintro ⟨s,U⟩ ⟨h,_⟩
    have he : s = t := mem_singleton_iff.mp h
    exact he ▸ hpos U
  obtain ⟨O,W,hO,_,htO,hW,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hp
  obtain ⟨δ,hδ,hδO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (htO (mem_singleton t)))
  refine ⟨δ/2,by positivity,?_⟩
  intro s hs U
  have hsO : s ∈ O := by
    apply hδO
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hs.1,hs.2,hδ]
  exact hsub (show (s,U) ∈ O ×ˢ W from ⟨hsO,hW (mem_univ U)⟩)

/-- The entropy derivative of the constructed polynomial solution at all
forward times, including zero, from positivity of the initial density alone. -/
theorem suPolynomialHeat_entropy_forward (E : ι → S) {n : ℕ} (c : C n) {t : ℝ} (ht : 0 ≤ t)
    (hinit : ∀ U : G, 0 < suPolynomialEval (J := J) (n := n) c (specialUnitaryMatrix (J := J) U)) :
    HasDerivAt (fun s => testEntropy nuSU (fun U : G =>
      suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)))
      (-(∫ U : G, suEnergy E (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t)
        (suPolynomialHeat (J := J) (ι := ι) (n := n) E c t) (specialUnitaryMatrix (J := J) U) /
        suPolynomialHeat (J := J) (ι := ι) (n := n) E c t (specialUnitaryMatrix (J := J) U) ∂nuSU)) t := by
  obtain ⟨m,hm,hL⟩ := suPolynomialHeat_pos (J := J) (ι := ι) E c hinit
  let F (s : ℝ) (U : G) := suPolynomialHeat (J := J) (ι := ι) (n := n) E c s (specialUnitaryMatrix (J := J) U)
  have hc : Continuous (Function.uncurry F) :=
    (suPolynomialHeat_continuous_joint (J := J) (ι := ι) (n := n) E c).comp
      (continuous_fst.prodMk ((specialUnitaryMatrix_continuous (J := J)).comp continuous_snd))
  obtain ⟨δ,hδ,hp⟩ := suExists_positive_slab (J := J) (u := F) hc (fun U => hm.trans_le (hL t ht U))
  exact suPolynomialHeat_entropy (J := J) (ι := ι) (n := n) E c
    (a := t-δ) (b := t+δ) (by linarith) (by linarith) hp

#print axioms suLaplace_nonneg_of_min
#print axioms suHeat_preserves_lowerBound
#print axioms suPolynomialHeat_pos
#print axioms suPolynomialHeat_entropy_forward

end
end SeparableVolume
