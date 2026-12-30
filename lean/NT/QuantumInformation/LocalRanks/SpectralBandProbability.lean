import NT.QuantumInformation.LocalRanks.SpectralCubeBand
import Mathlib.Analysis.Complex.Exponential

open Finset Set MeasureTheory
open scoped BigOperators Pointwise ENNReal
namespace SeparableVolume
noncomputable section

/-- In the ordinary simplex chart, the source's absolutely separable
spectral band includes the reconstructed coordinate too. -/
def spectralBand (m : ℕ) (c : ℝ) : Set (Fin m→ℝ) :=
  {v | ∀ i,|(((m+1:ℕ):ℝ)*completedSpectrum v i)-1|≤c}

lemma affine_cubeBand_subset {m : ℕ} {c : ℝ} (hc : 0<c) (hc₁ : c≤1) :
    (fun y : Fin m→ℝ => (fun _ : Fin m => 1/((m+1:ℕ):ℝ)) +
        (c/((m+1:ℕ):ℝ)) • y) '' cubeBand (Fin m) 1 ⊆
      spectralBand m c ∩ simplexBody m 1 := by
  let n := ((m+1:ℕ):ℝ)
  have hn : 0<n := Nat.cast_pos.mpr (Nat.succ_pos _)
  rintro _ ⟨y,hy,rfl⟩
  let x : Fin m→ℝ := (fun _ => 1/n)+(c/n) • y
  have hsum : (∑ i,x i)=(m:ℝ)/n+(c/n)*(∑ i,y i) := by
    simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    ring
  have hnat : (m:ℝ)+1=n := by unfold n; push_cast; rfl
  have h₀ : n * completedSpectrum x 0-1= -c*(∑ i,y i) := by
    change n*(1-(∑ i,x i))-1=_
    rw [hsum,← hnat]
    have hn' : (m:ℝ)+1≠0 := by positivity
    field_simp
    <;> ring
  have hcoord (j : Fin m) : n*completedSpectrum x j.succ-1=c*y j := by
    change n*(1/n+(c/n)*y j)-1=_
    field_simp
    <;> ring
  have hband : x∈spectralBand m c := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change |n*completedSpectrum x 0-1|≤c
      rw [h₀,abs_mul,abs_neg,abs_of_pos hc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hc.le
    · change |n*completedSpectrum x j.succ-1|≤c
      rw [hcoord,abs_mul,abs_of_pos hc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ((mem_centeredCube.mp hy.1) j) hc.le
  refine ⟨hband,?_,?_⟩
  · intro i
    have h := (abs_le.mp (hband i.succ)).1
    change -c≤n*x i-1 at h
    apply nonneg_of_mul_nonneg_right _ hn
    linarith only [h,hc₁]
  · have h := (abs_le.mp (hband 0)).1
    change -c≤n*(1-∑ i,x i)-1 at h
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hn
    linarith only [h,hc₁]

lemma translate_volume {m : ℕ} (u : Fin m→ℝ) (S : Set (Fin m→ℝ)) :
    volume ((fun x => u+x) '' S)=volume S := by
  let e := MeasurableEquiv.addLeft u
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume u
  change volume (e '' S)=volume S
  rw [← he.measure_preimage_equiv (e '' S),Set.preimage_image_eq _ e.injective]

theorem spectralBand_real_probability_lower (m : ℕ) {c : ℝ} (hc : 0<c) (hc₁ : c≤1) :
    (uniformSimplexChart m).real (spectralBand m c)≥
      (m.factorial:ℝ)*((2*c)/((m+1:ℕ):ℝ))^m/(2*(2*(m:ℝ)+1)) := by
  let n := ((m+1:ℕ):ℝ)
  let r := c/n
  let u : Fin m→ℝ := fun _ => 1/n
  let S := (fun y : Fin m→ℝ => u+r • y) '' cubeBand (Fin m) 1
  have hr : 0≤r := by unfold r n; positivity
  have hsub : S⊆spectralBand m c∩simplexBody m 1 := affine_cubeBand_subset hc hc₁
  have hf : (volume : Measure (Fin m→ℝ)) (spectralBand m c∩simplexBody m 1)≠⊤ :=
    ne_top_of_le_ne_top (by rw [simplexBody_volume]; simp [Nat.factorial_ne_zero])
      (measure_mono Set.inter_subset_right)
  have hvol : volume S = ENNReal.ofReal (r^m)*volume (cubeBand (Fin m) 1) := by
    unfold S
    have he : (fun y : Fin m→ℝ => u+r • y) '' cubeBand (Fin m) 1 =
        (fun y : Fin m→ℝ => u+y) '' (r • cubeBand (Fin m) 1) := by
      change _ = (fun y : Fin m→ℝ => u+y) '' ((fun y : Fin m→ℝ => r • y) '' cubeBand (Fin m) 1)
      rw [Set.image_image]
    rw [he]
    rw [translate_volume,Measure.addHaar_smul_of_nonneg volume hr,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hlb := centeredCube_band_volume_lower m
  unfold Measure.real at hlb ⊢
  rw [uniformSimplexChart,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply' (measurable_simplexBody _ _),ENNReal.toReal_mul,ENNReal.toReal_natCast]
  have hm := measureReal_mono hsub hf
  simp only [Measure.real,hvol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)] at hm
  have h := (mul_le_mul_of_nonneg_left hlb (pow_nonneg hr m)).trans hm
  calc
    _ = (m.factorial:ℝ)*(r^m*((2:ℝ)^m/(2*(2*(m:ℝ)+1)))) := by
      have hbase : (2*c)/((m+1:ℕ):ℝ)=2*r := by unfold r n; ring
      rw [hbase,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem factorial_gt_exp_scale (m : ℕ) : ((m:ℝ)/Real.exp 1)^m≤m.factorial := by
  rw [div_pow,← Real.exp_nat_mul,mul_one]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
    (Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg m) m) |>.trans_eq (mul_comm _ _)

/-- The Pauli band has exponentially large spectral probability when
the smaller subsystem size is fixed, without replacing the source
simplex law by another eigenvalue ensemble. -/
theorem spectralBand_simple_lower {m : ℕ} (hm : 0<m) {c : ℝ} (hc : 0<c) (hc₁ : c≤1) :
    (uniformSimplexChart m).real (spectralBand m c)≥
      (c/Real.exp 1)^m/(2*(2*(m:ℝ)+1)) := by
  refine le_trans ?_ (spectralBand_real_probability_lower m hc hc₁)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := factorial_gt_exp_scale m
  have h₀ : (c/Real.exp 1)≤((m:ℝ)/Real.exp 1)*((2*c)/((m+1:ℕ):ℝ)) := by
    have hm₁ : (1:ℝ)≤m := by exact_mod_cast hm
    have hN : (0:ℝ)<((m+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    field_simp
    push_cast
    linarith only [hm₁]
  calc
    _ ≤ (((m:ℝ)/Real.exp 1)*((2*c)/((m+1:ℕ):ℝ)))^m :=
      pow_le_pow_left₀ (by positivity) h₀ _
    _ = ((m:ℝ)/Real.exp 1)^m*((2*c)/((m+1:ℕ):ℝ))^m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

#print axioms spectralBand_real_probability_lower
#print axioms spectralBand_simple_lower
end
end SeparableVolume
