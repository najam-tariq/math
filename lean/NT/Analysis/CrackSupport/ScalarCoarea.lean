import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Rat

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

/-- Extended counting measure of the actual section, including sections
that have infinitely many parameters. -/
def sliceMultiplicity (f : ℝ → ℝ) (S : Set ℝ) (y : ℝ) : ℝ≥0∞ :=
  (S ∩ f ⁻¹' {y}).encard

private theorem fiber_indicator_of_injOn {f : ℝ → ℝ} {P : Set ℝ} (hf : InjOn f P) (y : ℝ) :
    sliceMultiplicity f P y = (f '' P).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ f '' P
  · rw [indicator_of_mem hy]
    obtain ⟨a,ha,rfl⟩ := hy
    have he : P ∩ f ⁻¹' {f a} = {a} := by
      ext x
      constructor
      · intro hx
        exact mem_singleton_iff.mpr (hf hx.1 ha (mem_singleton_iff.mp hx.2))
      · intro hx
        have heq : x = a := mem_singleton_iff.mp hx
        subst x
        exact ⟨ha,rfl⟩
    simp [sliceMultiplicity,he]
  · rw [indicator_of_notMem hy]
    have he : P ∩ f ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ⟨x,hx.1,mem_singleton_iff.mp hx.2⟩
    simp [sliceMultiplicity,he]

private theorem fiber_iUnion {f : ℝ → ℝ} (P : ℕ → Set ℝ)
    (hd : Pairwise (Disjoint on P)) (hi : ∀ i, InjOn f (P i)) (y : ℝ) :
    sliceMultiplicity f (⋃ i, P i) y =
      ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  let Q (i : ℕ) := P i ∩ f ⁻¹' {y}
  have hQ : (⋃ i, P i) ∩ f ⁻¹' {y} = ⋃ i, Q i := by
    rw [iUnion_inter]
  have hdis : (univ : Set ℕ).PairwiseDisjoint Q := by
    intro i _ j _ hij
    exact (hd hij).mono inter_subset_left inter_subset_left
  unfold sliceMultiplicity
  rw [hQ, ← ENNReal.tsum_set_one, ENNReal.tsum_biUnion (f := fun _ : ℝ => 1) hdis]
  apply tsum_congr
  intro i
  rw [ENNReal.tsum_set_one]
  exact fiber_indicator_of_injOn (hi i) y

/-- Change of variables on disjoint injective pieces, with no artificial
identification of different preimages at the same level. -/
theorem scalar_coarea_on_pieces {f : ℝ → ℝ} (P : ℕ → Set ℝ)
    (hm : ∀ i, MeasurableSet (P i)) (hd : Pairwise (Disjoint on P))
    (hf : ∀ i x, x ∈ P i → HasDerivAt f (deriv f x) x) (hi : ∀ i, InjOn f (P i))
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    Measurable (sliceMultiplicity f (⋃ i, P i)) ∧
    (∫⁻ y, w y * sliceMultiplicity f (⋃ i, P i) y) =
      ∫⁻ x in ⋃ i, P i, ENNReal.ofReal |deriv f x| * w (f x) := by
  classical
  have hD (i : ℕ) (x : ℝ) (hx : x ∈ P i) : HasDerivWithinAt f (deriv f x) (P i) x :=
    (hf i x hx).hasDerivWithinAt
  have himg (i : ℕ) : MeasurableSet (f '' P i) :=
    measurable_image_of_fderivWithin (hm i) (fun x hx => (hD i x hx).hasFDerivWithinAt) (hi i)
  constructor
  · have he : sliceMultiplicity f (⋃ i, P i) =
        fun y => ∑' i, (f '' P i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      funext (fiber_iUnion P hd hi)
    rw [he]
    exact Measurable.ennreal_tsum (fun i => measurable_const.indicator (himg i))
  · have he (y : ℝ) : w y * sliceMultiplicity f (⋃ i, P i) y =
        ∑' i, (f '' P i).indicator w y := by
      rw [fiber_iUnion P hd hi, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      by_cases hy : y ∈ f '' P i <;> simp [hy]
    simp_rw [he]
    rw [lintegral_tsum (fun i => (hw.indicator (himg i)).aemeasurable), lintegral_iUnion hm hd]
    apply tsum_congr
    intro i
    rw [lintegral_indicator (himg i), lintegral_image_eq_lintegral_abs_deriv_mul (hm i) (hD i) (hi i)]

private theorem regular_deriv_open {f : ℝ → ℝ} {a b : ℝ} (h : ContDiffOn ℝ 1 f (Ioo a b)) :
    IsOpen {x | x ∈ Ioo a b ∧ deriv f x ≠ 0} := by
  have hc := h.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hx'⟩
  have hD : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
  have hfx := (hc x hx).continuousAt hD
  have hN : ∀ᶠ z in 𝓝 x, deriv f z ≠ 0 :=
    hfx.tendsto.eventually (isOpen_compl_singleton.mem_nhds hx')
  exact hD.and hN

theorem regular_deriv_has_injective_interval {f : ℝ → ℝ} {a b x : ℝ}
    (h : ContDiffOn ℝ 1 f (Ioo a b)) (hx : x ∈ Ioo a b) (hx' : deriv f x ≠ 0) :
    ∃ q r : ℚ, x ∈ Ioo (q : ℝ) r ∧
      Ioo (q : ℝ) r ⊆ {v | v ∈ Ioo a b ∧ deriv f v ≠ 0} ∧ InjOn f (Ioo (q : ℝ) r) := by
  have hD : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b := isOpen_Ioo.mem_nhds hx
  have hc := (h.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl x hx).continuousAt hD
  have h0 : ∀ y ∈ Ioo a b, ContinuousAt f y := fun y hy =>
    (h.continuousOn y hy).continuousAt (isOpen_Ioo.mem_nhds hy)
  rcases lt_or_gt_of_ne hx' with hxneg|hxpos
  · have hn : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b ∧ deriv f z < 0 :=
      hD.and (hc.tendsto.eventually (Iio_mem_nhds hxneg))
    obtain ⟨l,u,⟨hl,hu⟩,hlen⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hl
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hu
    have hs : Ioo (q : ℝ) r ⊆ Ioo l u := Ioo_subset_Ioo hq₁.le hr₂.le
    refine ⟨q,r,⟨hq₂,hr₁⟩,fun y hy => ⟨(hlen (hs hy)).1,(hlen (hs hy)).2.ne⟩, ?_⟩
    apply StrictAntiOn.injOn
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun y hy => (h0 y (hlen (hs hy)).1).continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      exact (hlen (hs hy)).2
  · have hn : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b ∧ 0 < deriv f z :=
      hD.and (hc.tendsto.eventually (Ioi_mem_nhds hxpos))
    obtain ⟨l,u,⟨hl,hu⟩,hlen⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hl
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn hu
    have hs : Ioo (q : ℝ) r ⊆ Ioo l u := Ioo_subset_Ioo hq₁.le hr₂.le
    refine ⟨q,r,⟨hq₂,hr₁⟩,fun y hy => ⟨(hlen (hs hy)).1,(hlen (hs hy)).2.ne'⟩, ?_⟩
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun y hy => (h0 y (hlen (hs hy)).1).continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      exact (hlen (hs hy)).2

private theorem regular_deriv_partition {f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (h : ContDiffOn ℝ 1 f (Ioo a b)) (hS : MeasurableSet S) :
    ∃ P : ℕ → Set ℝ, (⋃ i, P i) = S ∩ {x | x ∈ Ioo a b ∧ deriv f x ≠ 0} ∧
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧ ∀ i, InjOn f (P i) := by
  classical
  obtain ⟨E,hE⟩ := (Set.to_countable (univ : Set (ℚ × ℚ))).exists_eq_range Set.univ_nonempty
  let O : Set ℝ := {x | x ∈ Ioo a b ∧ deriv f x ≠ 0}
  let K (i : ℕ) : Set ℝ := Ioo ((E i).1 : ℝ) ((E i).2 : ℝ)
  let P (i : ℕ) : Set ℝ := if K i ⊆ O ∧ InjOn f (K i) then S ∩ K i else ∅
  have hP (i : ℕ) : MeasurableSet (P i) := by
    unfold P
    split
    · exact hS.inter measurableSet_Ioo
    · exact MeasurableSet.empty
  have hu : (⋃ i, P i) = S ∩ O := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      unfold P at hi
      split at hi
      · rename_i hK
        exact ⟨hi.1,hK.1 hi.2⟩
      · exact (notMem_empty x hi).elim
    · rintro ⟨hx,hxo⟩
      obtain ⟨q,r,hqr,hsub,hinj⟩ := regular_deriv_has_injective_interval h hxo.1 hxo.2
      have hqr' : (q,r) ∈ range E := hE ▸ mem_univ _
      obtain ⟨i,hei⟩ := hqr'
      have hk : K i = Ioo (q : ℝ) r := by simp [K,hei]
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x ∈ if K i ⊆ O ∧ InjOn f (K i) then S ∩ K i else ∅
      rw [hk, if_pos ⟨hsub,hinj⟩]
      exact ⟨hx,hqr⟩
  refine ⟨disjointed P, (iUnion_disjointed (f := P)).trans hu, MeasurableSet.disjointed hP,
    disjoint_disjointed P,?_⟩
  intro i
  have hp : InjOn f (P i) := by
    unfold P
    split
    · rename_i hK
      exact hK.2.mono inter_subset_right
    · exact injOn_empty _
  exact hp.mono (disjointed_subset P i)

/-- Scalar coarea on an arbitrary measurable restriction of a C¹ interval.
Critical values do not alter the count almost everywhere, by the actual
one-dimensional Sard theorem; arbitrary measurable weights are allowed. -/
theorem scalar_coarea {f : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (h : ContDiffOn ℝ 1 f (Ioo a b)) (hS : MeasurableSet S) (hsub : S ⊆ Ioo a b)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (sliceMultiplicity f S) volume ∧
    (∫⁻ y, w y * sliceMultiplicity f S y) = ∫⁻ x in S, ENNReal.ofReal |deriv f x| * w (f x) := by
  classical
  let O : Set ℝ := {x | x ∈ Ioo a b ∧ deriv f x ≠ 0}
  let T := S ∩ O
  let C := S \ O
  have hT : MeasurableSet T := hS.inter (regular_deriv_open h).measurableSet
  have hf (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt f (deriv f x) x :=
    ((h x hx).differentiableWithinAt (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hc (x : ℝ) (hx : x ∈ C) : deriv f x = 0 := by
    by_contra hn
    exact hx.2 ⟨hsub hx.1,hn⟩
  have hnull : volume (f '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x (hsub hx.1)).hasDerivWithinAt.hasFDerivWithinAt)
    intro x hx
    rw [ContinuousLinearMap.det_toSpanSingleton, hc x hx]
  have heq : sliceMultiplicity f S =ᵐ[volume] sliceMultiplicity f T := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
    unfold sliceMultiplicity
    have he : S ∩ f ⁻¹' {y} = T ∩ f ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨hx,hxy⟩
        refine ⟨⟨hx,?_⟩,hxy⟩
        by_contra hn
        exact hy ⟨x,⟨hx,hn⟩,mem_singleton_iff.mp hxy⟩
      · exact fun hx => ⟨hx.1.1,hx.2⟩
    rw [he]
  obtain ⟨P,hPU,hPm,hPd,hPi⟩ := regular_deriv_partition h hS
  change (⋃ i, P i) = T at hPU
  have hPf (i : ℕ) (x : ℝ) (hx : x ∈ P i) : HasDerivAt f (deriv f x) x := by
    apply hf x
    have he : x ∈ T := by rw [←hPU]; exact mem_iUnion.mpr ⟨i,hx⟩
    exact hsub he.1
  have ⟨hm,hco⟩ := scalar_coarea_on_pieces P hPm hPd hPf hPi w hw
  rw [hPU] at hm hco
  refine ⟨hm.aemeasurable.congr heq.symm,?_⟩
  calc
    _ = ∫⁻ y, w y * sliceMultiplicity f T y := lintegral_congr_ae (heq.mono fun y hy => by rw [hy])
    _ = ∫⁻ x in T, ENNReal.ofReal |deriv f x| * w (f x) := hco
    _ = _ := by
      rw [←lintegral_indicator hT, ←lintegral_indicator hS]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ S
      · by_cases ho : x ∈ O
        · rw [indicator_of_mem (show x ∈ T from ⟨hx,ho⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (show x ∉ T from fun h => ho h.2), indicator_of_mem hx, hc x ⟨hx,ho⟩]
          simp
      · rw [indicator_of_notMem (show x ∉ T from fun h => hx h.1),indicator_of_notMem hx]

#print axioms scalar_coarea_on_pieces
#print axioms scalar_coarea

end
end MumfordShah
