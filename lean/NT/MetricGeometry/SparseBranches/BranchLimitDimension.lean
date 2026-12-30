import NT.MetricGeometry.SparseBranches.BranchScaleObstruction
import NT.MetricGeometry.SparseBranches.LocalCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace SparseBranching
noncomputable section

/-- A metric approximation hypothesis on a cofinal square subsequence.
It records the forward small-distortion and approximate coverage
properties separately from existence of a pointed measured tangent. -/
def HasSquareBallApproximations {Y : Type*} [MetricSpace Y]
    (p : TowerLimit) (o : Y) (m : ℕ → ℕ) : Prop :=
  ∀ (R : ℕ) (ε : ℝ), 0<ε → ∀ᶠ k in atTop,
    ∃ f : TowerLimit → Y,
      (∀ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
        ∀ y∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
          |dist (f x) (f y)-dist x y/radius ((m k)^2)|≤ε) ∧
      ∀ y∈Metric.ball o (R:ℝ), ∃ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
        dist y (f x)<ε

lemma squareApprox_isometry {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {p : TowerLimit} {o : Y} {m : ℕ → ℕ} (h : HasSquareBallApproximations p o m)
    (e : Y ≃ᵢ Z) : HasSquareBallApproximations p (e o) m := by
  intro R ε hε
  filter_upwards [h R ε hε] with k hk
  obtain ⟨f,hd,hs⟩ := hk
  refine ⟨e ∘ f,?_,?_⟩
  · intro x hx y hy
    simpa only [Function.comp_apply,e.isometry.dist_eq] using hd x hx y hy
  · intro z hz
    obtain ⟨y,rfl⟩ := e.surjective z
    have hy : y∈Metric.ball o (R:ℝ) := by
      change dist (e y) (e o)<_ at hz
      rwa [e.isometry.dist_eq] at hz
    obtain ⟨x,hx,hh⟩ := hs y hy
    exact ⟨x,hx,by simpa only [Function.comp_apply,e.isometry.dist_eq] using hh⟩

/-- The count and mesh of a finite cover of a bounded ball in a
space approximated by the square rescalings. -/
structure SquareCover {Y : Type*} [MetricSpace Y] (o : Y) (R K : ℕ) where
  Index : Type
  fintypeIndex : Fintype Index
  cells : Index → Set Y
  card_le : @Fintype.card Index fintypeIndex ≤ 2^(2*(R+1)+1)*(2*(R+1)*K+1)
  covers : Metric.ball o (R:ℝ) ⊆ ⋃ i, cells i
  ediam_le : ∀ i, Metric.ediam (cells i) ≤ ENNReal.ofReal (5/(K:ℝ))

theorem squareApprox_cover {Y : Type*} [MetricSpace Y] {p : TowerLimit} {o : Y} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) (h : HasSquareBallApproximations p o m) (R K : ℕ) (hK : 0<K) :
    Nonempty (SquareCover o R K) := by
  let ε : ℝ := 1/(K:ℝ)
  have hε : 0<ε := one_div_pos.mpr (Nat.cast_pos.mpr hK)
  have ht := (distortionRatio_square_tends_zero.comp hm).eventually (gt_mem_nhds hε)
  obtain ⟨k,hk⟩ := ((h R ε hε).and ht).exists
  obtain ⟨⟨f,hd,hcover⟩,hδ⟩ := hk
  let n := (m k)^2
  let B := Metric.ball p (((R+1:ℕ):ℝ)*radius n)
  have hδ' : distortionBudget n/radius n<ε := hδ
  obtain ⟨T,hcard,hT,hdT⟩ := limit_local_cover p n (R+1) K hK
  let U (i : LocalCoverIndex n (project n p) (R+1) K) := Metric.thickening ε (f '' (T i ∩ B))
  refine ⟨⟨_,inferInstance,U,hcard,?_,?_⟩⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hcover y hy
    have hx' : x∈B := hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hT hx')
    exact mem_iUnion.mpr ⟨i,Metric.mem_thickening_iff.mpr ⟨f x,⟨x,⟨hi,hx'⟩,rfl⟩,hxy⟩⟩
  · intro i
    apply Metric.ediam_le_of_forall_dist_le
    intro y hy z hz
    obtain ⟨_,⟨a,⟨haT,haB⟩,rfl⟩,hya⟩ := Metric.mem_thickening_iff.mp hy
    obtain ⟨_,⟨b,⟨hbT,hbB⟩,rfl⟩,hzb⟩ := Metric.mem_thickening_iff.mp hz
    have hs := (abs_le.mp (hd a haB b hbB)).2
    have hmesh : dist a b/radius n≤ε+distortionBudget n/radius n := by
      have hp := div_le_div_of_nonneg_right (hdT i a haT b hbT) (radius_pos n).le
      rw [add_div,div_right_comm (radius n) (K:ℝ),div_self (radius_pos n).ne'] at hp
      exact hp
    have htri₁ := dist_triangle y (f a) z
    have htri₂ := dist_triangle (f a) (f b) z
    rw [dist_comm (f b) z] at htri₂
    have he : 5/(K:ℝ)=5*ε := by dsimp [ε]; ring
    rw [he]
    linarith only [htri₁,htri₂,hya,hzb,hs,hδ',hmesh]

def meshCoeff (R : ℕ) : ℕ := 2^(2*(R+1)+1)*(2*(R+1)+1)

lemma squareCover_linear {Y : Type*} [MetricSpace Y] {o : Y} {R K : ℕ}
    (c : SquareCover o R K) (hK : 0<K) :
    @Fintype.card c.Index c.fintypeIndex ≤ meshCoeff R*K := by
  refine c.card_le.trans ?_
  unfold meshCoeff
  have hle : 2*(R+1)*K+1≤(2*(R+1)+1)*K := by
    rw [Nat.add_mul,one_mul]
    omega
  exact (Nat.mul_le_mul_left _ hle).trans_eq (Nat.mul_assoc _ _ _).symm

lemma meshBudget_zero (R : ℕ) {s : ℝ} (hs : 1<s) :
    Tendsto (fun k : ℕ => ENNReal.ofReal ((meshCoeff R:ℝ)*((k:ℝ)+1)*(5/((k:ℝ)+1))^s))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun k : ℕ => ((k:ℝ)+1)^(1-s)) atTop (𝓝 0) := by
    rw [show 1-s= -(s-1) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp ht
  have he (k : ℕ) : (meshCoeff R:ℝ)*((k:ℝ)+1)*(5/((k:ℝ)+1))^s =
      ((meshCoeff R:ℝ)*(5:ℝ)^s)*((k:ℝ)+1)^(1-s) := by
    have hp : 0<(k:ℝ)+1 := by positivity
    rw [Real.div_rpow (by norm_num) hp.le,Real.rpow_sub hp,Real.rpow_one]
    ring
  simpa only [he,mul_zero,ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=((meshCoeff R:ℝ)*(5:ℝ)^s))).mul hr)

theorem squareApprox_hausdorff_ball_zero {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {p : TowerLimit} {o : Y} {m : ℕ→ℕ}
    (hm : Tendsto m atTop atTop) (h : HasSquareBallApproximations p o m) (R : ℕ)
    {s : ℝ} (hs : 1<s) : μH[s] (Metric.ball o (R:ℝ))=0 := by
  let C (k : ℕ) := Classical.choice (squareApprox_cover hm h R (k+1) (Nat.succ_pos k))
  letI (k : ℕ) : Fintype (C k).Index := (C k).fintypeIndex
  have hd : Tendsto (fun k : ℕ => ENNReal.ofReal (5/((k:ℝ)+1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(5:ℝ))).mul ht.inv_tendsto_atTop)
  have hb : ∀ᶠ k in atTop, (∑ i : (C k).Index,Metric.ediam ((C k).cells i)^s)
      ≤ENNReal.ofReal ((meshCoeff R:ℝ)*((k:ℝ)+1)*(5/((k:ℝ)+1))^s) := by
    apply Eventually.of_forall
    intro k
    have hdia (i : (C k).Index) : Metric.ediam ((C k).cells i)≤ENNReal.ofReal (5/((k:ℝ)+1)) := by
      simpa only [Nat.cast_succ] using (C k).ediam_le i
    have hcount : (Fintype.card (C k).Index : ℝ≥0∞)≤(meshCoeff R:ℝ≥0∞)*((k:ℝ≥0∞)+1) := by
      exact_mod_cast squareCover_linear (C k) (Nat.succ_pos k)
    calc
      _ ≤ ∑ _ : (C k).Index, (ENNReal.ofReal (5/((k:ℝ)+1)))^s :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hdia i) (by linarith)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ENNReal.ofReal_mul (show 0≤(meshCoeff R:ℝ)*((k:ℝ)+1) by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
          ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
        gcongr
  have hG := Measure.hausdorffMeasure_le_liminf_sum s (Metric.ball o (R:ℝ)) _ hd
    (fun k => (C k).cells)
    (Eventually.of_forall fun k i => by simpa only [Nat.cast_succ] using (C k).ediam_le i)
    (Eventually.of_forall fun k => (C k).covers)
  exact le_antisymm (hG.trans ((liminf_le_liminf hb).trans_eq (meshBudget_zero R hs).liminf_eq)) bot_le

theorem squareApprox_dimH_at_most_one {Y : Type*} [MetricSpace Y] {p : TowerLimit}
    {o : Y} {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) (h : HasSquareBallApproximations p o m) :
    dimH (univ : Set Y) ≤ 1 := by
  borelize Y
  rw [← Metric.iUnion_ball_nat_succ o,dimH_iUnion]
  apply iSup_le
  intro R
  apply dimH_le
  intro d hd
  by_contra! hgt
  have hgt' : (1:ℝ)<(d:ℝ) := by exact_mod_cast hgt
  have hz := squareApprox_hausdorff_ball_zero hm h (R+1) hgt'
  rw [Nat.cast_succ] at hz
  rw [hz] at hd
  exact ENNReal.zero_ne_top hd

#print axioms squareApprox_cover
#print axioms squareApprox_dimH_at_most_one

end
end SparseBranching
