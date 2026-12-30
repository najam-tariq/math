import NT.MetricGeometry.SparseBranches.PointedMetricLimit
import NT.MetricGeometry.SparseBranches.NormalizedBlowupMass

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SparseBranching
noncomputable section

/-- Countable nearest-point search with an explicit tolerance gives
a Borel choice on the covered set. No measurable-selection axiom
for arbitrary sets is needed. -/
theorem exists_measurable_choice_near {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z] (g : ℕ → Y) (hdense : DenseRange g)
    (i : TowerLimit → Z) (hi : Continuous i) (j : Y → Z) (hj : Isometry j)
    {B : Set TowerLimit} (hB : MeasurableSet B) {ε : ℝ} (hε : 0<ε)
    (h : ∀ x∈B, ∃ y : Y, dist (i x) (j y)<ε) :
    ∃ f : TowerLimit → Y, Measurable f ∧ ∀ x∈B, dist (i x) (j (f x))<2*ε := by
  classical
  let P (x : TowerLimit) (n : ℕ) := (x∉B ∧ n=0) ∨ (x∈B ∧ dist (i x) (j (g n))<2*ε)
  have ht (x : TowerLimit) : ∃ n, P x n := by
    by_cases hx : x∈B
    · obtain ⟨y,hy⟩ := h x hx
      obtain ⟨n,hn⟩ := hdense.exists_dist_lt y hε
      have hh := dist_triangle (i x) (j y) (j (g n))
      rw [hj.dist_eq] at hh
      exact ⟨n,Or.inr ⟨hx,by linarith only [hh,hy,hn]⟩⟩
    · exact ⟨0,Or.inl ⟨hx,rfl⟩⟩
  have hP (n : ℕ) : MeasurableSet {x | P x n} := by
    change MeasurableSet ((Bᶜ ∩ {x : TowerLimit | n=0}) ∪
      (B ∩ (i ⁻¹' Metric.ball (j (g n)) (2*ε))))
    exact (hB.compl.inter (MeasurableSet.const _)).union
      (hB.inter (Metric.isOpen_ball.measurableSet.preimage hi.measurable))
  let f (x : TowerLimit) := g (Nat.find (ht x))
  refine ⟨f,Measurable.find (fun n => measurable_const) hP ht,?_⟩
  intro x hx
  exact ((Nat.find_spec (ht x)).resolve_left (fun hn => hn.1 hx)).2

/-- Measurable forward comparisons fixing the basepoint, with
explicit control of distances and coverage of the smaller ball. -/
def HasAnchoredBorelApproximations {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    (p : TowerLimit) (o : Y) (m : ℕ→ℕ) : Prop :=
  ∀ (R : ℕ) (ε : ℝ), 0<ε → ∀ᶠ k in atTop, ∃ f : TowerLimit → Y, Measurable f ∧ f p=o ∧
    (∀ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
      ∀ y∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
       |dist (f x) (f y)-scaledDist (m k) x y|≤ε) ∧
    ∀ y∈Metric.ball o (R:ℝ), ∃ x∈Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2)),
      dist y (f x)<ε

theorem HasAnchoredSquareEmbeddings.borelApprox {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {p : TowerLimit} {o : Y} {m : ℕ→ℕ}
    (h : HasAnchoredSquareEmbeddings p o m) (g : ℕ → Y) (hg : DenseRange g) :
    HasAnchoredBorelApproximations p o m := by
  classical
  intro R ε hε
  let δ := ε/5
  have hδ : 0<δ := by dsimp only [δ]; positivity
  filter_upwards [h R δ hδ] with k hk
  obtain ⟨Z,d,hex⟩ := hk
  letI := d
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  obtain ⟨i,j,hj,hi,hp,hf,hb⟩ := hex
  let B := Metric.ball p (((R+1:ℕ):ℝ)*radius ((m k)^2))
  have hL : LipschitzWith ⟨(radius ((m k)^2))⁻¹, inv_nonneg.mpr (radius_pos _).le⟩ i := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hi]
    change dist x y/radius ((m k)^2)≤(radius ((m k)^2))⁻¹*dist x y
    rw [div_eq_mul_inv,mul_comm]
  obtain ⟨f,hfm,hclose⟩ := exists_measurable_choice_near g hg i hL.continuous j hj
    (B:=B) Metric.isOpen_ball.measurableSet hδ hf
  let F := ({p} : Set TowerLimit).piecewise (fun _ => o) f
  have hF0 : F p=o := by simp [F]
  have hFclose (x : TowerLimit) (hx : x∈B) : dist (i x) (j (F x))<2*δ := by
    by_cases he : x=p
    · subst x
      rw [hF0]
      linarith only [hp,hδ]
    · have hm : x∉({p} : Set TowerLimit) := he
      simpa [F,Set.piecewise,hm] using hclose x hx
  refine ⟨F,measurable_const.piecewise (MeasurableSet.singleton p) hfm,?_,?_,?_⟩
  · exact hF0
  · intro x hx y hy
    have hx' := hFclose x hx
    have hy' := hFclose y hy
    have h₁ := dist_triangle4 (j (F x)) (i x) (i y) (j (F y))
    have h₂ := dist_triangle4 (i x) (j (F x)) (j (F y)) (i y)
    rw [dist_comm (j (F x)) (i x),hi,hj.dist_eq] at h₁
    rw [dist_comm (j (F y)) (i y),hi,hj.dist_eq] at h₂
    have hδε : 5*δ=ε := by dsimp [δ]; ring
    exact abs_le.mpr ⟨by linarith only [h₁,h₂,hx',hy',hδ,hδε],
      by linarith only [h₁,h₂,hx',hy',hδ,hδε]⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hb y hy
    refine ⟨x,hx,?_⟩
    have htri := dist_triangle (j y) (i x) (j (F x))
    rw [hj.dist_eq] at htri
    have hxf := hFclose x hx
    have hδε : 5*δ=ε := by dsimp [δ]; ring
    linarith only [htri,hxy,hxf,hδ,hδε]

/-- A bound on pushed-forward normalized mass in any target ball.
The cutoff excludes regions on which the comparison is unspecified. -/
theorem normalizedApprox_mass_sandwich {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : TowerLimit} {o : Y} {n : ℕ} {L ε T : ℝ} (_hL : 0<L) (hε : 0≤ε)
    (hT : T+ε≤L) (f : TowerLimit → Y) (hm : Measurable f) (hp : f p=o)
    (h : ∀ x∈Metric.ball p (L*radius n),
        |dist (f x) (f p)-dist x p/radius n|≤ε) :
    let μ := normalizedBallLaw p (radius n)
    let ν := (μ.restrict (Metric.ball p (L*radius n))).map f
    μ (Metric.ball p ((T-ε)*radius n))≤ν (Metric.ball o T) ∧
      ν (Metric.ball o T)≤μ (Metric.ball p ((T+ε)*radius n)) := by
  let μ := normalizedBallLaw p (radius n)
  change μ (Metric.ball p ((T-ε)*radius n))≤
      (Measure.map f (μ.restrict (Metric.ball p (L*radius n)))) (Metric.ball o T) ∧ _
  rw [Measure.map_apply hm Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage hm)]
  have hr := radius_pos n
  constructor
  · apply measure_mono
    intro x hx
    have hl : T-ε≤L := by linarith only [hT,hε]
    have hxL : x∈Metric.ball p (L*radius n) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hl hr.le) hx
    refine ⟨?_,hxL⟩
    have hx' : dist x p<(T-ε)*radius n := hx
    have hxd := (div_lt_iff₀ hr).mpr hx'
    have hd := (abs_le.mp (h x hxL)).2
    change dist (f x) o<T
    rw [hp] at hd
    linarith only [hxd,hd]
  · apply measure_mono
    rintro x ⟨hx,hxL⟩
    have hx' : dist (f x) o<T := hx
    have hd := (abs_le.mp (h x hxL)).1
    rw [hp] at hd
    change dist x p<(T+ε)*radius n
    apply (div_lt_iff₀ hr).mp
    linarith only [hx',hd]

/-- A single sequence of Borel comparisons on growing balls, with
distance error tending to zero. -/
structure BorelSquareSequence (Y : Type) [MetricSpace Y] [MeasurableSpace Y]
    (p : TowerLimit) (o : Y) where
  subseq : ℕ → ℕ
  strict : StrictMono subseq
  maps : ℕ → TowerLimit → Y
  measurableMaps : ∀ k, Measurable (maps k)
  atBase : ∀ k, maps k p=o
  distortion : ∀ k,
    ∀ x∈Metric.ball p (((k+1+1:ℕ):ℝ)*radius ((subseq k)^2)),
    ∀ y∈Metric.ball p (((k+1+1:ℕ):ℝ)*radius ((subseq k)^2)),
      |dist (maps k x) (maps k y)-scaledDist (subseq k) x y|≤1/((k:ℝ)+1)
  covers : ∀ k, ∀ y∈Metric.ball o ((k+1:ℕ):ℝ),
    ∃ x∈Metric.ball p (((k+1+1:ℕ):ℝ)*radius ((subseq k)^2)),
      dist y (maps k x)<1/((k:ℝ)+1)

def largerSchedule (threshold : ℕ→ℕ) : ℕ→ℕ
  | 0 => threshold 0
  | k+1 => max (threshold (k+1)) (largerSchedule threshold k+1)

lemma largerSchedule_le (t : ℕ→ℕ) (k : ℕ) : t k≤largerSchedule t k := by
  cases k
  · rfl
  · exact le_max_left _ _

lemma largerSchedule_strict (t : ℕ→ℕ) : StrictMono (largerSchedule t) :=
  strictMono_nat_of_lt_succ fun k => (Nat.lt_succ_self (largerSchedule t k)).trans_le (le_max_right _ _)

theorem HasAnchoredBorelApproximations.sequence {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    {p : TowerLimit} {o : Y} {m : ℕ→ℕ} (hm : StrictMono m)
    (h : HasAnchoredBorelApproximations p o m) : Nonempty (BorelSquareSequence Y p o) := by
  classical
  choose t ht using fun n => eventually_atTop.mp (h (n+1) (1/((n:ℝ)+1)) (by positivity))
  let v := largerSchedule t
  have hv n := ht n (v n) (largerSchedule_le t n)
  choose f hf hp hd hc using hv
  exact ⟨⟨m ∘ v,hm.comp (largerSchedule_strict t),f,hf,hp,hd,hc⟩⟩

/-- There is a pointed non-normed proper metric model together with
a single sequence of Borel rescaling maps into it. The measure
limits of the pushforwards remain a separate assertion. -/
theorem exists_non_normed_borel_square_sequence (p : TowerLimit) :
    ∃ Y : Type, ∃ d : MetricSpace Y, letI := d; letI : MeasurableSpace Y := borel Y
      ∃ o : Y, ProperSpace Y ∧ Nonempty (BorelSquareSequence Y p o) ∧
        ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
          IsEmpty (Y ≃ᵢ E) := by
  obtain ⟨N⟩ := squareNets_exist p
  obtain ⟨L⟩ := squareDistanceLimit_exists N
  let Y := SquareMetricLimit L
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  letI : Nonempty (NetLabel N) := ⟨none⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat (NetLabel N)
  have hd : DenseRange (limitLabel L ∘ a) := by
    change Dense (range (limitLabel L ∘ a))
    rw [range_comp,ha.range_eq,image_univ]
    exact limitLabel_dense L
  have he := squareMetricLimit_anchoredEmbeddings L
  refine ⟨Y,inferInstance,limitOrigin L,squareMetricLimit_proper L,
    (he.borelApprox (limitLabel L ∘ a) hd).sequence L.mono,?_⟩
  intro E _ _ _
  exact ⟨fun e => noSquareApprox_finite_normed L.mono.tendsto_atTop
    (squareApprox_isometry (squareApprox_of_commonEmbeddings he.common) e)⟩

/-- The normalized measures transported by the Borel comparisons,
restricted to their controlled source balls. -/
def BorelSquareSequence.localPush {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    {p : TowerLimit} {o : Y} (A : BorelSquareSequence Y p o) (k : ℕ) : Measure Y :=
  ((normalizedBallLaw p (radius ((A.subseq k)^2))).restrict
    (Metric.ball p (((k+1+1:ℕ):ℝ)*radius ((A.subseq k)^2)))).map (A.maps k)

instance BorelSquareSequence.localPush_finite {Y : Type} [MetricSpace Y] [MeasurableSpace Y]
    {p : TowerLimit} {o : Y} (A : BorelSquareSequence Y p o) (k : ℕ) :
    IsFiniteMeasure (A.localPush k) := by
  unfold localPush
  letI := normalizedBallLaw_finite p (radius_pos ((A.subseq k)^2))
  infer_instance

theorem BorelSquareSequence.localPush_eventually_ball_bound {Y : Type} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : TowerLimit} {o : Y}
    (A : BorelSquareSequence Y p o) (j : ℕ) :
    ∀ᶠ k in atTop, A.localPush k (Metric.ball o ((2:ℝ)^j)) ≤ (128:ℝ≥0∞)^(j+1) := by
  filter_upwards [eventually_ge_atTop (2^j : ℕ)] with k hk
  let τ := (1:ℝ)/((k:ℝ)+1)
  have hτ : τ≤1 := (div_le_iff₀ (by positivity)).mpr (by simp)
  have hR : (2:ℝ)^j≤(k:ℝ) := by exact_mod_cast hk
  have hdom : (2:ℝ)^j+τ≤((k+1+1:ℕ):ℝ) := by push_cast; linarith only [hR,hτ]
  let r := radius ((A.subseq k)^2)
  have ham := (normalizedApprox_mass_sandwich (n:=(A.subseq k)^2)
    (L:=((k+1+1:ℕ):ℝ)) (ε:=τ) (T:=(2:ℝ)^j) (by positivity) (by positivity) hdom
      (A.maps k) (A.measurableMaps k) (A.atBase k) (fun x hx =>
    A.distortion k x hx p (Metric.mem_ball_self
      (mul_pos (Nat.cast_pos.mpr (by omega)) (radius_pos _))))).2
  have hp : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
  have hb : (2:ℝ)^j+τ≤2^(j+1) := by
    rw [pow_succ]
    linarith only [hp,hτ]
  have hsub : Metric.ball p (((2:ℝ)^j+τ)*r) ⊆ Metric.ball p ((2:ℝ)^(j+1)*r) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hb (radius_pos _).le)
  exact ham.trans ((measure_mono hsub).trans
    (normalizedBallLaw_bigBall_bound p (radius_pos _) (j+1)))

#print axioms BorelSquareSequence.localPush_eventually_ball_bound

#print axioms exists_non_normed_borel_square_sequence

#print axioms HasAnchoredSquareEmbeddings.borelApprox
#print axioms normalizedApprox_mass_sandwich

end
end SparseBranching
