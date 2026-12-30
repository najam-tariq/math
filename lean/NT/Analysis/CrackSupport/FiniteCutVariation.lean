import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter MeasureTheory Finset
open scoped ENNReal Topology Interval

namespace MumfordShah
noncomputable section

private theorem variation_on_uncut_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Icc a b) volume)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    |f b - f a| ≤ ∫ t in Icc a b, |g t| := by
  have hI : IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hf t (uIcc_of_le hab ▸ ht)) hI
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at he
  rw [← he]
  exact abs_integral_le_integral_abs

private theorem exists_between_cut_and_remaining {K : Finset ℝ} {b : ℝ}
    (hK : K.Nonempty) (hKb : ∀ t ∈ K, t < b) :
    ∃ v : ℝ, K.min' hK < v ∧ v < b ∧ ∀ t ∈ K.erase (K.min' hK), v < t := by
  let c := K.min' hK
  let R := K.erase c
  by_cases hR : R.Nonempty
  · let d := R.min' hR
    have hd : d ∈ R := min'_mem R hR
    have hcd : c < d := min'_lt_of_mem_erase_min' K hK hd
    have hdb : d < b := hKb d (mem_of_mem_erase hd)
    refine ⟨(c+d)/2, by linarith only [hcd], by linarith only [hcd,hdb], ?_⟩
    intro t ht
    have h := R.min'_le t ht
    linarith only [h,hcd]
  · have hcb := hKb c (min'_mem K hK)
    refine ⟨(c+b)/2, by linarith only [hcb], by linarith only [hcb], ?_⟩
    intro t ht
    exact (hR ⟨t,ht⟩).elim

/-- A bounded fit on a real segment with a finite list of actual interior
cuts. Variation within every intact piece is controlled by its integrable
derivative; crossing each cut costs at most twice the fit bound.  No trace
or limit of the fit at a cut is assumed. -/
theorem bounded_fit_variation {f g : ℝ → ℝ} {M a b : ℝ} (K : Finset ℝ) (hab : a ≤ b)
    (hK : (↑K : Set ℝ) ⊆ Ioo a b)
    (hf : ∀ t ∈ Icc a b, t ∉ K → HasDerivAt f (g t) t)
    (hB : ∀ t ∈ Icc a b, t ∉ K → |f t| ≤ M)
    (hI : IntegrableOn g (Icc a b) volume) :
    |f b - f a| ≤ (∫ t in Icc a b, |g t|) + 2*M*(K.card : ℝ) := by
  classical
  induction K using Finset.strongInductionOn generalizing a b with
  | _ K ih =>
    by_cases hKn : K.Nonempty
    · let c := K.min' hKn
      have hc : c ∈ K := min'_mem K hKn
      have hac : a < c := (hK hc).1
      have hcb : c < b := (hK hc).2
      let u := (a+c)/2
      have hau : a < u := by dsimp [u]; linarith only [hac]
      have huc : u < c := by dsimp [u]; linarith only [hac]
      obtain ⟨v,hcv,hvb,hvK⟩ := exists_between_cut_and_remaining hKn (fun t ht => (hK ht).2)
      let R := K.erase c
      have hl : Icc a u ⊆ Icc a b := Icc_subset_Icc le_rfl (huc.trans hcb).le
      have hr : Icc v b ⊆ Icc a b := Icc_subset_Icc (hac.trans hcv).le le_rfl
      have hlK (t : ℝ) (ht : t ∈ Icc a u) : t ∉ K := by
        intro h
        have ht' : c ≤ t := K.min'_le t h
        exact (not_lt_of_ge ht') (ht.2.trans_lt huc)
      have hrK (t : ℝ) (ht : t ∈ Icc v b) (hh : t ∉ R) : t ∉ K := by
        intro htK
        have htc : t ≠ c := (hcv.trans_le ht.1).ne'
        exact hh (mem_erase.mpr ⟨htc,htK⟩)
      have hvR : v ∉ R := fun hv => (lt_irrefl _) (hvK _ hv)
      have hR : (↑R : Set ℝ) ⊆ Ioo v b := by
        intro t ht
        exact ⟨hvK t ht, (hK (mem_of_mem_erase ht)).2⟩
      have h₁ : |f u - f a| ≤ ∫ t in Icc a u, |g t| := variation_on_uncut_interval hau.le
        (hI.mono_set hl) (fun t ht => hf t (hl ht) (hlK t ht))
      have h₂ : |f b - f v| ≤ (∫ t in Icc v b, |g t|) + 2*M*(R.card : ℝ) :=
        ih R (erase_ssubset hc) hvb.le hR (fun t ht hn => hf t (hr ht) (hrK t ht hn))
          (fun t ht hn => hB t (hr ht) (hrK t ht hn)) (hI.mono_set hr)
      have huB := hB u (hl ⟨hau.le,le_rfl⟩) (hlK u ⟨hau.le,le_rfl⟩)
      have hvB := hB v (hr ⟨le_rfl,hvb.le⟩) (hrK v ⟨le_rfl,hvb.le⟩ hvR)
      have hm : |f v - f u| ≤ 2*M := (abs_sub _ _).trans (by linarith only [huB,hvB])
      have hg : IntegrableOn (fun t => |g t|) (Icc a b) volume := hI.abs
      have hDis : Disjoint (Icc a u) (Icc v b) := by
        apply Set.disjoint_left.mpr
        intro t ht₁ ht₂
        exact (not_le_of_gt (huc.trans hcv)) (ht₂.1.trans ht₁.2)
      have hsum : (∫ t in Icc a u, |g t|) + (∫ t in Icc v b, |g t|) ≤ ∫ t in Icc a b, |g t| := by
        rw [← setIntegral_union hDis measurableSet_Icc (hg.mono_set hl) (hg.mono_set hr)]
        exact setIntegral_mono_set hg (ae_of_all _ fun _ => abs_nonneg _) (union_subset hl hr).eventuallyLE
      have hcard : (K.card : ℝ) = (R.card : ℝ) + 1 := by
        exact_mod_cast (card_erase_add_one hc).symm
      calc
        |f b - f a| = |(f b - f v) + (f v - f u) + (f u - f a)| := by ring_nf
        _ ≤ (|f b - f v| + |f v - f u|) + |f u - f a| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (∫ t in Icc a b, |g t|) + 2*M*(K.card : ℝ) := by
          rw [hcard]
          linarith only [h₁,h₂,hm,hsum]
    · have h0 : K = ∅ := not_nonempty_iff_eq_empty.mp hKn
      have he := variation_on_uncut_interval hab hI (fun t ht => hf t ht (by simp [h0]))
      simpa [h0] using he

#print axioms bounded_fit_variation

end
end MumfordShah
