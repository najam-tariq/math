/- Frozen reference for family 003. Keep separate from the candidate import graph. -/
import NT.Geometry.RankTwoEntropy.RankTwo
import NT.Geometry.RankTwoEntropy.Stationary
import NT.Geometry.RankTwoEntropy.OrbitCount
import NT.Geometry.RankTwoEntropy.Curvature

open Set Filter Topology
open scoped ENNReal

namespace GromovEntropy

noncomputable section

variable {G K Y : Type*} [Group G] [Group K]

def StationaryData.OnCore (D : StationaryData) : Prop :=
  ∀ᵐ x ∂D.measure, D.leftRadius x=0 ∧ D.rightRadius x=0

/-- The covering-space data for the identity maps from the rescaled
product to the fixed product. A representative is a minimal cycle in
the pullback cover carrying the specified nonzero top class. The
support-to-image rule only applies after the stationary measure has
been shown to concentrate on the axial torus. -/
structure ProductModel (G K Y : Type*) [Group G] [Group K]
    (DG : LengthCount G) (DK : LengthCount K) where
  targetCompact : Prop
  targetNonpositive : Prop
  euclideanFactor : Prop
  compact_target : targetCompact
  nonpositive_target : targetNonpositive
  euclidean_forces_null : euclideanFactor → ∃ (x : Fin 2 → ℝ) (y : Fin 3 → ℝ),
    (x≠0 ∨ y≠0) ∧ ∀ (u : Fin 2 → ℝ) (v : Fin 3 → ℝ),
       curvatureAmount x u+curvatureAmount y v=0
  degree : Scale → ℤ
  degree_identity : ∀ j, degree j = 1
  baseVolume : ℝ
  baseVolume_pos : 0 < baseVolume
  ambientVolume : Scale → ℝ
  volume_law : ∀ j, ambientVolume j =
    baseVolume * ((surfaceLengthScale j)^2*(threeLengthScale j)^3)
  Representative : Scale → Subgroup (G × K) → Type
  projection : ∀ j H, Representative j H → Set Y
  area : ∀ j H, Representative j H → ℝ
  flatImage : ConjClasses G × ConjClasses K → Set Y
  flat_minimizer : ∀ j, ∃ H, RankTwo H ∧ Nonempty (Representative j H)
  axialView :
    ∀ j H (a : G) (b : K), PrimitiveAxis a → PrimitiveAxis b →
      H ≤ axisProduct a b → (H.subgroupOf (axisProduct a b)).FiniteIndex →
      ∀ R : Representative j H, ∃ D : StationaryData,
        D.OnCore → projection j H R = flatImage (ConjClasses.mk a,ConjClasses.mk b) ∧
          (surfaceLengthScale j * threeLengthScale j) *
            (DG.length (ConjClasses.mk a)*DK.length (ConjClasses.mk b)) ≤ area j H R

variable {DG : LengthCount G} {DK : LengthCount K}

theorem ProductModel.no_euclidean_factor (M : ProductModel G K Y DG DK) :
    ¬ M.euclideanFactor := by
  intro h
  obtain ⟨x,y,hne,hn⟩ := M.euclidean_forces_null h
  obtain ⟨rfl,rfl⟩ := no_product_curvature_null hn
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

theorem ProductModel.volume_preserved (M : ProductModel G K Y DG DK) (j : Scale) :
    M.ambientVolume j = M.baseVolume := by rw [M.volume_law,product_volume_scale,mul_one]

theorem ProductModel.positive_degree (M : ProductModel G K Y DG DK) (j : Scale) :
    0 < M.degree j := by rw [M.degree_identity]; decide

/-- Geometrically distinct projections: the same subset of Y is counted
once, regardless of the number of cover representatives giving it.
The condition uses the non-strict volume cutoff in the source. -/
def ProductModel.counted (M : ProductModel G K Y DG DK) (j : Scale) (t : ℝ) : Set (Set Y) :=
  {S | ∃ (H : Subgroup (G × K)), RankTwo H ∧
    ∃ R : M.Representative j H, M.projection j H R = S ∧ M.area j H R ≤ t}

def ProductModel.number (M : ProductModel G K Y DG DK) (j : Scale) (t : ℝ) : ℕ :=
  (M.counted j t).ncard

theorem class_ne_one {g : G} (hg : g ≠ 1) : ConjClasses.mk g ≠ 1 := by
  intro he
  rw [ConjClasses.one_eq_mk_one,ConjClasses.mk_eq_mk_iff_isConj] at he
  exact hg (isConj_one_right.mp he.symm)

theorem ProductModel.counted_in_product (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) (t : ℝ) :
    M.counted j t ⊆ M.flatImage ''
      (DG.short (t/((j.val:ℝ)*DK.systole)) ×ˢ DK.short (t/((j.val:ℝ)*DG.systole))) := by
  rintro S ⟨H,hr,R,rfl,harea⟩
  obtain ⟨a,b,ha,hb,hle,hi,_⟩ := rank_two_axes axesG axesK H hr
  obtain ⟨D,hD⟩ := M.axialView j H a b ha hb hle hi R
  obtain ⟨hproj,hbound⟩ := hD D.concentrated
  rw [product_area_scale] at hbound
  have hA := class_ne_one ha.1
  have hB := class_ne_one hb.1
  have hla := DG.length_lower _ hA
  have hlb := DK.length_lower _ hB
  have hla0 : 0≤DG.length (ConjClasses.mk a) := DG.systole_pos.le.trans hla
  have hlb0 : 0≤DK.length (ConjClasses.mk b) := DK.systole_pos.le.trans hlb
  have hj : (0:ℝ)<j.val := by exact_mod_cast j.property
  refine ⟨(ConjClasses.mk a,ConjClasses.mk b),⟨⟨hA,?_⟩,⟨hB,?_⟩⟩,hproj.symm⟩
  · apply (le_div_iff₀ (mul_pos hj DK.systole_pos)).2
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb hla0) hj.le
    nlinarith only [hh,hbound,harea]
  · apply (le_div_iff₀ (mul_pos hj DG.systole_pos)).2
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hla hlb0) hj.le
    nlinarith only [hh,hbound,harea]

def jointRate (DG : LengthCount G) (DK : LengthCount K) : ℝ :=
  DG.rate/DK.systole + DK.rate/DG.systole

theorem ProductModel.count_finite (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) {t : ℝ} (ht : 0≤t) :
    (M.counted j t).Finite := by
  have hj : (0:ℝ)<j.val := by exact_mod_cast j.property
  have h1 := DG.bounded_finite (t/((j.val:ℝ)*DK.systole)) (by positivity [DK.systole_pos])
  have h2 := DK.bounded_finite (t/((j.val:ℝ)*DG.systole)) (by positivity [DG.systole_pos])
  exact (((h1.prod h2).image M.flatImage).subset (M.counted_in_product axesG axesK j t))

theorem ProductModel.count_bound (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) {t : ℝ} (ht : 0≤t) :
    (M.number j t : ℝ) ≤ DG.prefactor*DK.prefactor *
      Real.exp ((jointRate DG DK / (j.val:ℝ))*t) := by
  have hj : (0:ℝ)<j.val := by exact_mod_cast j.property
  let A := t/((j.val:ℝ)*DK.systole)
  let B := t/((j.val:ℝ)*DG.systole)
  have hA : 0≤A := by dsimp [A]; positivity [DK.systole_pos]
  have hB : 0≤B := by dsimp [B]; positivity [DG.systole_pos]
  have hf := (DG.bounded_finite A hA).prod (DK.bounded_finite B hB)
  have hc := (Set.ncard_le_ncard (M.counted_in_product axesG axesK j t) (hf.image _)).trans
    (Set.ncard_image_le hf)
  have H : (((DG.short A ×ˢ DK.short B).ncard) : ℝ) ≤
      (DG.prefactor * Real.exp (DG.rate * A)) * (DK.prefactor * Real.exp (DK.rate * B)) := by
    rw [Set.ncard_prod, Nat.cast_mul]
    exact mul_le_mul (DG.bounded_count A hA) (DK.bounded_count B hB)
      (Nat.cast_nonneg _) (by positivity [DG.prefactor_pos])
  calc
    _ ≤ ((DG.short A ×ˢ DK.short B).ncard : ℝ) := by exact_mod_cast hc
    _ ≤ _ := H
    _ = _ := by
      have harg : (jointRate DG DK / (j.val:ℝ))*t = DG.rate*A + DK.rate*B := by
        unfold A B jointRate
        have hd1 : DG.systole ≠ 0 := DG.systole_pos.ne'
        have hd2 : DK.systole ≠ 0 := DK.systole_pos.ne'
        field_simp [hj.ne',hd1,hd2]
      rw [harg,Real.exp_add]
      ring


theorem ProductModel.number_eventually_pos (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) :
    ∀ᶠ t in Filter.atTop, 0 < M.number j t := by
  obtain ⟨H,hh,⟨R⟩⟩ := M.flat_minimizer j
  apply Filter.eventually_atTop.mpr
  refine ⟨max 0 (M.area j H R + 1),?_⟩
  intro t ht
  have h0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hlt : M.area j H R < t := by linarith [(le_max_right 0 (M.area j H R+1)).trans ht]
  have hne : (M.counted j t).Nonempty :=
    ⟨M.projection j H R,H,hh,R,rfl,hlt.le⟩
  exact (Set.ncard_pos (M.count_finite axesG axesK j h0)).mpr hne

/-- Extended logarithm at zero; eventually all the counts under consideration are positive. -/
def rateAt (N : ℝ → ℕ) (t : ℝ) : EReal :=
  if N t=0 then ⊥ else ((Real.log (N t:ℝ) / t : ℝ):EReal)

def entropy (N : ℝ → ℕ) : EReal := Filter.liminf (rateAt N) Filter.atTop

theorem entropy_of_exp_bound (N : ℝ → ℕ) {C B : ℝ} (hC : 0<C)
    (h : ∀ t, 0≤t → (N t:ℝ) ≤ C * Real.exp (B*t)) :
    entropy N ≤ (B:EReal) := by
  have hrate : ∀ᶠ t in Filter.atTop,
      rateAt N t ≤ (((Real.log C)/t+B:ℝ):EReal) := by
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
    by_cases hz : N t=0
    · simp [rateAt,hz]
    · rw [rateAt,if_neg hz,EReal.coe_le_coe_iff]
      have h1 : 0 < (N t:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hh := Real.log_le_log h1 (h t ht.le)
      rw [Real.log_mul hC.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
      apply (div_le_iff₀ ht).2
      calc
        _ ≤ Real.log C+B*t := hh
        _ = _ := by field_simp [ht.ne']
  have he : Tendsto (fun t : ℝ => Real.log C / t + B) atTop (𝓝 B) := by
    simpa only [mul_zero,zero_add,div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul (Real.log C)).add_const B
  have he' : Tendsto (fun t : ℝ => ((Real.log C/t+B:ℝ):EReal)) atTop (𝓝 (B:EReal)) :=
    (continuous_coe_real_ereal.tendsto B).comp he
  exact (Filter.liminf_le_liminf hrate).trans_eq he'.liminf_eq

def ProductModel.entropy (M : ProductModel G K Y DG DK) (j : Scale) : EReal :=
  GromovEntropy.entropy (M.number j)

theorem ProductModel.entropy_nonneg (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) :
    0 ≤ M.entropy j := by
  unfold ProductModel.entropy GromovEntropy.entropy
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [M.number_eventually_pos axesG axesK j, eventually_gt_atTop (0:ℝ)] with t hn ht
  rw [rateAt,if_neg hn.ne',← EReal.coe_zero,EReal.coe_le_coe_iff]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) ht.le

theorem ProductModel.entropy_upper (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) (j : Scale) :
    M.entropy j ≤ ((jointRate DG DK / (j.val:ℝ):ℝ):EReal) :=
  entropy_of_exp_bound _ (mul_pos DG.prefactor_pos DK.prefactor_pos) fun _ ht =>
    M.count_bound axesG axesK j ht

/-- For every proposed positive lower-bound constant one member of
this one fixed-target, fixed-volume family violates the bound. -/
theorem gromov_rank_two_counterexample (M : ProductModel G K Y DG DK)
    (axesG : HasAxes G) (axesK : HasAxes K) :
    ¬ M.euclideanFactor ∧
    ∀ c : ℝ, 0<c → ∃ j : Scale, M.entropy j <
      ((c*(M.ambientVolume j)^(-(2/5:ℝ)):ℝ):EReal) := by
  refine ⟨M.no_euclidean_factor,?_⟩
  intro c hc
  let w := c*M.baseVolume^(-(2/5:ℝ))
  have hw : 0<w := mul_pos hc (Real.rpow_pos_of_pos M.baseVolume_pos _)
  let C := jointRate DG DK
  have hC : 0≤C :=
    add_nonneg (div_nonneg DG.rate_nonneg DK.systole_pos.le)
      (div_nonneg DK.rate_nonneg DG.systole_pos.le)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/w)
  have hn0 : (0:ℝ)<n := (div_nonneg hC hw.le).trans_lt hn
  let j : Scale := ⟨n,by exact_mod_cast hn0⟩
  have hb : C/(j.val:ℝ)<w := (div_lt_iff₀ hn0).2 (by
    have hh := (div_lt_iff₀ hw).1 hn
    simpa [mul_comm] using hh)
  refine ⟨j,?_⟩
  rw [M.volume_preserved]
  exact lt_of_le_of_lt (M.entropy_upper axesG axesK j) (EReal.coe_lt_coe_iff.mpr hb)

/-- The factor inputs from a compact hyperbolic quotient. The axis
restrictions, orbit separation, fundamental-set radius and ball-volume
bound are supplied by geometry. Exponential counting is derived. -/
structure FactorData (G X : Type*) [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [MulAction G X] where
  axes : HasAxes G
  packing : OrbitPacking G X
  translationLength : ConjClasses G → ℝ
  systole : ℝ
  systole_pos : 0 < systole
  lower : ∀ c ≠ 1, systole ≤ translationLength c
  fundamentalRadius : ℝ
  radius_nonneg : 0 ≤ fundamentalRadius
  meetsAxis : ∀ c ≠ 1, ∃ (g : G) (y : X), ConjClasses.mk g = c ∧
    dist y packing.base ≤ fundamentalRadius ∧ dist (g • y) y = translationLength c

def FactorData.count {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    (D : FactorData G X) : LengthCount G :=
  LengthCount.ofPacking D.packing D.translationLength D.systole D.fundamentalRadius
    D.systole_pos D.radius_nonneg D.lower D.meetsAxis

/-- The negation using the underlying product geometry. No abstract
estimate on the entropy or the number of minimal images is an input. -/
theorem gromov_1983_rank_two_false {X₁ X₂ : Type*}
    [PseudoMetricSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁] [MulAction G X₁]
    [PseudoMetricSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂] [MulAction K X₂]
    (S : FactorData G X₁) (T : FactorData K X₂)
    (M : ProductModel G K Y S.count T.count) :
    M.targetCompact ∧ M.targetNonpositive ∧ ¬ M.euclideanFactor ∧
    (∀ j, 0<M.degree j ∧ M.ambientVolume j = M.baseVolume) ∧
    ∀ c : ℝ, 0<c → ∃ j : Scale, M.entropy j <
      ((c*(M.ambientVolume j)^(-(2/5:ℝ)):ℝ):EReal) := by
  obtain ⟨hE,hB⟩ := gromov_rank_two_counterexample M S.axes T.axes
  exact ⟨M.compact_target,M.nonpositive_target,hE,
    fun j => ⟨M.positive_degree j,M.volume_preserved j⟩,hB⟩

#print axioms gromov_1983_rank_two_false
#print axioms gromov_rank_two_counterexample

end
end GromovEntropy
