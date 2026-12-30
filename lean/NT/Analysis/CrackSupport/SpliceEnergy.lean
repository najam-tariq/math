import NT.Analysis.CrackSupport.CollarReplacementData

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MumfordShah
noncomputable section

/-- An energy patch records the actual masked density and Euclidean
Hausdorff length restricted to a specified physical set. -/
def AdmissiblePair.regionEnergy (P : AdmissiblePair) (S : Set Plane) (μ ν : ℝ) (g : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ z in S, P.maskedBulk μ g z) + ENNReal.ofReal ν * μH[1] (S ∩ P.cracks.cut)

theorem AdmissiblePair.regionEnergy_union (P : AdmissiblePair) {S T : Set Plane}
    (hT : MeasurableSet T) (hST : Disjoint S T) (μ ν : ℝ) (g : Plane → ℝ) :
    P.regionEnergy (S ∪ T) μ ν g = P.regionEnergy S μ ν g + P.regionEnergy T μ ν g := by
  have hD : Disjoint (S∩P.cracks.cut) (T∩P.cracks.cut) := hST.mono inter_subset_left inter_subset_left
  unfold AdmissiblePair.regionEnergy
  rw [lintegral_union hT hST,union_inter_distrib_right,
    measure_union hD (hT.inter P.cracks.cut_measurable),mul_add]
  have hp (a b c d : ℝ≥0∞) : (a+b)+(c+d)=(a+c)+(b+d) := by
    simp only [add_assoc]
    rw [add_left_comm b c d]
  exact hp _ _ _ _

theorem AdmissiblePair.regionEnergy_strip (P : AdmissiblePair) {J : Set ℝ}
    (hJ : J ⊆ Ioo 0 1) (μ ν : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    P.regionEnergy (stripRegion J) μ ν g=P.stripEnergy J μ ν g :=
  (P.stripEnergy_eq_maskedBulk hJ μ ν hg).symm

theorem AdmissiblePair.energy_split_site (P : AdmissiblePair) (j : ℕ) (μ ν : ℝ)
    {g : Plane → ℝ} (hg : Measurable g) :
    energy μ ν g P=P.stripEnergy (testInterval j) μ ν g+
      P.regionEnergy (unitSquare \ stripRegion (testInterval j)) μ ν g := by
  let S := stripRegion (testInterval j)
  have hU : S ∪ (unitSquare \ S)=unitSquare :=
    union_diff_cancel (stripRegion_subset_square (testInterval_subset_square j))
  have hM : MeasurableSet (unitSquare \ S) := by
    rw [← stripRegion_unit]
    exact (stripRegion_measurable measurableSet_Ioo).diff (stripRegion_measurable measurableSet_Ioo)
  calc
    _ = P.regionEnergy unitSquare μ ν g := by
      rw [P.energy_eq_full_strip,← P.regionEnergy_strip Subset.rfl μ ν hg,stripRegion_unit]
    _ = P.regionEnergy S μ ν g+P.regionEnergy (unitSquare \ S) μ ν g := by
      exact (congrArg (fun W => P.regionEnergy W μ ν g) hU.symm).trans
        (P.regionEnergy_union hM disjoint_sdiff_right μ ν g)
    _ = _ := by
      exact congrArg (fun x : ℝ≥0∞ => x+P.regionEnergy (unitSquare \ S) μ ν g)
        (P.regionEnergy_strip (testInterval_subset_square j) μ ν hg)

theorem AdmissiblePair.maskedBulk_eq_of_local_fit {P Q : AdmissiblePair} (μ : ℝ) (g : Plane → ℝ)
    {z : Plane} (hCut : z ∈ P.cracks.cut ↔ z ∈ Q.cracks.cut)
    (hf : P.fit =ᶠ[𝓝 z] Q.fit) : P.maskedBulk μ g z=Q.maskedBulk μ g z := by
  by_cases hp : z ∈ unitSquare \ P.cracks.cut
  · have hq : z ∈ unitSquare \ Q.cracks.cut := ⟨hp.1,fun h => hp.2 (hCut.mpr h)⟩
    rw [P.maskedBulk_eq_intact μ g hp,Q.maskedBulk_eq_intact μ g hq]
    unfold AdmissiblePair.originalBulkDensity AdmissiblePair.horizontalDerivative AdmissiblePair.verticalDerivative
    simp only [indicator_of_mem hp,indicator_of_mem hq,hf.fderiv_eq,hf.self_of_nhds]
  · have hq : z ∉ unitSquare \ Q.cracks.cut := fun h => hp ⟨h.1,fun hh => h.2 (hCut.mp hh)⟩
    rw [P.maskedBulk_zero_off_intact μ g hp,Q.maskedBulk_zero_off_intact μ g hq]

/-- Equality of the actual regional energy needs only the stated crack
restriction and local agreement of the fits, including near any seams. -/
theorem AdmissiblePair.regionEnergy_of_local_fit {P Q : AdmissiblePair} {S : Set Plane}
    (hS : MeasurableSet S) (μ ν : ℝ) (g : Plane → ℝ)
    (hCut : S∩P.cracks.cut=S∩Q.cracks.cut) (hf : ∀ z ∈ S, P.fit =ᶠ[𝓝 z] Q.fit) :
    P.regionEnergy S μ ν g=Q.regionEnergy S μ ν g := by
  unfold AdmissiblePair.regionEnergy
  rw [hCut]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with z hz
  have h : z ∈ P.cracks.cut ↔ z ∈ Q.cracks.cut := by
    constructor
    · intro hp
      exact ((hCut ▸ ⟨hz,hp⟩) : z ∈ S∩Q.cracks.cut).2
    · intro hq
      exact ((hCut.symm ▸ ⟨hz,hq⟩) : z ∈ S∩P.cracks.cut).2
  exact AdmissiblePair.maskedBulk_eq_of_local_fit μ g h (hf z hz)

def exteriorOfSite (j : ℕ) : Set Plane := unitSquare \ stripRegion (testInterval j)

theorem exteriorOfSite_measurable (j : ℕ) : MeasurableSet (exteriorOfSite j) := by
  unfold exteriorOfSite
  rw [← stripRegion_unit]
  exact (stripRegion_measurable measurableSet_Ioo).diff (stripRegion_measurable measurableSet_Ioo)

/-- What a geometric splice has to preserve on the two physical patches.
This is a statement about actual fits, cracks and neighborhoods, not
about equality of numerical energies as an assumption. -/
structure StripJoinMatch (N outer inner : AdmissiblePair) (j : ℕ) : Prop where
  cutInside : stripRegion (testInterval j)∩N.cracks.cut=stripRegion (testInterval j)∩inner.cracks.cut
  cutOutside : exteriorOfSite j∩N.cracks.cut=exteriorOfSite j∩outer.cracks.cut
  fitInside : ∀ z ∈ stripRegion (testInterval j), N.fit =ᶠ[𝓝 z] inner.fit
  fitOutside : ∀ z ∈ exteriorOfSite j, N.fit =ᶠ[𝓝 z] outer.fit

theorem StripJoinMatch.energy_eq {N outer inner : AdmissiblePair} {j : ℕ}
    (h : StripJoinMatch N outer inner j) (μ ν : ℝ) {g : Plane → ℝ} (hg : Measurable g) :
    energy μ ν g N = inner.stripEnergy (testInterval j) μ ν g +
      outer.regionEnergy (exteriorOfSite j) μ ν g := by
  have hi := AdmissiblePair.regionEnergy_of_local_fit
    (stripRegion_measurable (J := testInterval j) measurableSet_Ioo) μ ν g h.cutInside h.fitInside
  have ho := AdmissiblePair.regionEnergy_of_local_fit (exteriorOfSite_measurable j) μ ν g h.cutOutside h.fitOutside
  rw [N.energy_split_site j μ ν hg,← N.regionEnergy_strip (testInterval_subset_square j) μ ν hg,hi,
    inner.regionEnergy_strip (testInterval_subset_square j) μ ν hg]
  exact congrArg (_+·) ho

/-- Once an admissible pair realizes the local join, the uniform energy
gain follows with the full original energy, even when it is infinite. -/
theorem CollarReplacementData.global_gain_of_join {P N : AdmissiblePair} {j : ℕ}
    (D : CollarReplacementData P j) (h : StripJoinMatch N (P.siteCutoff j) D.interior j) :
    energy (siteMu j) (2/siteMu j) fixedImage N + ENNReal.ofReal (siteGap j/2) ≤
      energy (siteMu j) (2/siteMu j) fixedImage P := by
  let μ := siteMu j
  let ν := 2/μ
  let δ := siteGap j
  let Q := P.siteCutoff j
  let U := D.interior
  let J := testInterval j
  let O := Q.regionEnergy (exteriorOfSite j) μ ν fixedImage
  have hδ : 0≤δ := (siteGap_pos j).le
  have hImg := fixedImage_smooth.continuous.measurable
  have hN : energy μ ν fixedImage N = U.stripEnergy J μ ν fixedImage+O := h.energy_eq μ ν hImg
  have hQ : energy μ ν fixedImage Q = Q.stripEnergy J μ ν fixedImage+O := Q.energy_split_site j μ ν hImg
  have hGain : energy μ ν fixedImage N+ENNReal.ofReal (9*δ/16) ≤ energy μ ν fixedImage Q := by
    rw [hN,hQ,add_right_comm]
    exact add_le_add D.insideGain le_rfl
  have hTot := hGain.trans D.outsideBound
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (δ/16)) ENNReal.ofReal_ne_top
  rw [add_assoc,← ENNReal.ofReal_add (by positivity : 0≤δ/2) (by positivity : 0≤δ/16),
    show δ/2+δ/16=9*δ/16 by ring]
  exact hTot

def emptyCrackSystem : CrackSystem where
  count := 0
  arc i := Fin.elim0 i
  isolated := ∅
  isolatedWithin := by simp
  isolatedMissInterior i := Fin.elim0 i
  meetOnlyAtEndpoints := fun {i} => Fin.elim0 i

def zeroFitPair : AdmissiblePair where
  cracks := emptyCrackSystem
  fit := fun _ => 0
  differentiable := differentiableOn_const (0:ℝ)

theorem zeroFitPair_energy_finite (μ ν : ℝ) :
    energy μ ν fixedImage zeroFitPair ≠ ∞ := by
  have hC : zeroFitPair.cracks.cut = ∅ := by simp [zeroFitPair,emptyCrackSystem,CrackSystem.cut]
  have hV : volume unitSquare ≤ 1 := by
    rw [← stripRegion_unit]
    exact volume_strip_le_one measurableSet_Ioo Subset.rfl
  have hD (z : Plane) : dirichletDensity zeroFitPair.fit z=0 := by
    simp [dirichletDensity,zeroFitPair,gradSq]
  unfold energy
  simp only [hC,Set.diff_empty,measure_empty,mul_zero,add_zero]
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (μ^2*16))
    ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ _ in unitSquare, ENNReal.ofReal (μ^2*16) := by
      apply lintegral_mono_ae
      have hM : MeasurableSet unitSquare := by
        rw [← stripRegion_unit]
        exact stripRegion_measurable measurableSet_Ioo
      filter_upwards [ae_restrict_mem hM] with z hz
      have hI := fixedImage_bounded_in_square hz
      have hh := pow_le_pow_left₀ (abs_nonneg _) hI 2
      rw [sq_abs] at hh
      apply ENNReal.ofReal_le_ofReal
      rw [hD]
      change 0+μ^2*(0-fixedImage z)^2 ≤ μ^2*16
      rw [zero_add,zero_sub,neg_sq]
      exact mul_le_mul_of_nonneg_left (hh.trans_eq (by norm_num)) (sq_nonneg _)
    _ ≤ _ := by
      rw [setLIntegral_const]
      simpa only [mul_one] using mul_le_mul_right hV (ENNReal.ofReal (μ^2*16))

/-- The sole remaining input is realization of the geometric splice in
the actual finite-arc class. A verified join at the prepared sites gives
the original strict inequality of infima without a minimizer assumption. -/
theorem archivedCounterexample_of_eventual_splice
    (hGeom : ∀ᶠ j : ℕ in atTop, ∀ P : AdmissiblePair, SupportedIncludingEquality fixedImage 1 P →
      BoundedPlanarFit P → ∀ D : CollarReplacementData P j,
      ∃ N : AdmissiblePair, StripJoinMatch N (P.siteCutoff j) D.interior j) :
    ArchivedCounterexample := by
  refine ⟨fidelity_diverges.comp dyadicScale_diverges,?_⟩
  have hSite : ∀ᶠ j : ℕ in atTop, StrictPlanarGapAt (siteMu j) fixedImage := by
    filter_upwards [eventual_collar_replacement_data,hGeom] with j hReady hJoin
    let μ := siteMu j
    let ν := 2/μ
    let F (P : AdmissiblePair) := energy μ ν fixedImage P
    let a : ℝ≥0∞ := ⨅ P : AdmissiblePair, F P
    let e := ENNReal.ofReal (siteGap j/2)
    have ha : a≠∞ := ne_top_of_le_ne_top (zeroFitPair_energy_finite μ ν) (iInf_le F zeroFitPair)
    have he : e≠0 := by
      have hd := siteGap_pos j
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    have hLo : a+e ≤ ⨅ P : {P : AdmissiblePair // SupportedIncludingEquality fixedImage 1 P ∧ BoundedPlanarFit P}, F P.val := by
      apply le_iInf
      intro P
      obtain ⟨D⟩ := hReady P.val P.property.1 P.property.2
      obtain ⟨N,hN⟩ := hJoin P.val P.property.1 P.property.2 D
      have hlo : a≤F N := iInf_le F N
      exact (add_le_add hlo le_rfl).trans (D.global_gain_of_join hN)
    unfold StrictPlanarGapAt
    rw [fixedImage_supported_infimum_eq_bounded]
    exact (ENNReal.lt_add_right ha he).trans_le hLo
  obtain ⟨k,hk⟩ := eventually_atTop.mp hSite
  apply eventually_atTop.mpr
  refine ⟨k+1,?_⟩
  intro n hn
  have hi : k≤n-1 := by omega
  have he : n-1+1=n := by omega
  have hs := hk (n-1) hi
  unfold siteMu at hs
  rwa [he] at hs

#print axioms StripJoinMatch.energy_eq
#print axioms CollarReplacementData.global_gain_of_join
#print axioms zeroFitPair_energy_finite
#print axioms archivedCounterexample_of_eventual_splice

end
end MumfordShah
