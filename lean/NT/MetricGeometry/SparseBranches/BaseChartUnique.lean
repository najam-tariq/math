import NT.MetricGeometry.SparseBranches.HorizontalTransport

open Set Filter MeasureTheory
open scoped Topology NNReal
namespace SparseBranching
noncomputable section

/-- The one-coordinate first-order expansion in the full metric of
the limit, not just a derivative restricted to a horizontal sheet. -/
def HasBaseDifferential (f : TowerLimit→ℝ) (p : TowerLimit) (a : ℝ) : Prop :=
  Tendsto (fun q => (f q-f p-a*(limitBase q-limitBase p))/dist q p)
    (𝓝[univ \ {p}] p) (𝓝 0)

def farBase (x : RealPosition) : RealPosition :=
  if x.val=0 then ⟨1,by norm_num⟩ else ⟨0,by norm_num⟩

lemma farBase_ne (x : RealPosition) : (farBase x).val≠x.val := by
  by_cases h : x.val=0
  · simp [farBase,h]
  · simpa [farBase,h] using (show (0:ℝ)≠x.val from Ne.symm h)

def baseProbe (x : RealPosition) (n : ℕ) : RealPosition :=
  ⟨(1-radius n)*x.val+radius n*(farBase x).val,by
    have h : radius n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₀ : 0≤radius n := (radius_pos _).le
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h) x.property.1)
      (mul_nonneg h₀ (farBase x).property.1),?_⟩
    calc
      _ ≤ (1-radius n)*1+radius n*1 :=
        add_le_add (mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr h))
          (mul_le_mul_of_nonneg_left (farBase x).property.2 h₀)
      _ = 1 := by ring⟩

theorem baseProbe_tendsto (x : RealPosition) : Tendsto (baseProbe x) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have h : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [baseProbe] using (((tendsto_const_nhds (x:=(1:ℝ))).sub h).mul
    (tendsto_const_nhds (x:=x.val))).add (h.mul (tendsto_const_nhds (x:=(farBase x).val)))

lemma baseProbe_ne (x : RealPosition) (n : ℕ) : (baseProbe x n).val≠x.val := by
  intro h
  change (1-radius n)*x.val+radius n*(farBase x).val=x.val at h
  have hzero : radius n*((farBase x).val-x.val)=0 := by linarith only [h]
  exact farBase_ne x (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (radius_pos _).ne'))

/-- At every point the base coordinate has a sequence that realizes
its Lipschitz bound exactly, even at the ends of the interval. -/
theorem baseCoordinate_sharp_sequence (p : TowerLimit) :
    ∃ q : ℕ → TowerLimit,
      Tendsto q atTop (𝓝[univ \ {p}] p) ∧
      ∀ n, dist (q n) p=|limitBase (q n)-limitBase p| ∧ 0<dist (q n) p := by
  obtain ⟨⟨x,b⟩,rfl⟩ := streamPoint_surjective p
  let q (n : ℕ) := horizontalSheet b (baseProbe x n)
  let p' := horizontalSheet b x
  have hdist (n : ℕ) : dist (q n) p'=|((baseProbe x n).val)-x.val| :=
    (horizontalSheet_isometry b).dist_eq _ _
  have hpos (n : ℕ) : 0<dist (q n) p' := by
    rw [hdist,abs_pos,sub_ne_zero]
    exact baseProbe_ne x n
  refine ⟨q,?_,?_⟩
  · change Tendsto q atTop (𝓝[univ \ {p'}] p')
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(horizontalSheet_isometry b).continuous.continuousAt.tendsto.comp
      (baseProbe_tendsto x),Eventually.of_forall ?_⟩
    intro n
    refine ⟨mem_univ _,?_⟩
    exact fun h => (hpos n).ne' (dist_eq_zero.mpr h)
  · intro n
    exact ⟨hdist n,hpos n⟩

/-- The scalar base differential is unique whenever it exists. -/
theorem hasBaseDifferential_unique {f : TowerLimit→ℝ} {p : TowerLimit} {a b : ℝ}
    (ha : HasBaseDifferential f p a) (hb : HasBaseDifferential f p b) : a=b := by
  obtain ⟨q,hq,hsharp⟩ := baseCoordinate_sharp_sequence p
  have h₁ := ha.comp hq
  have h₂ := hb.comp hq
  have hz : Tendsto (fun n =>
      |(f (q n)-f p-a*(limitBase (q n)-limitBase p))/dist (q n) p -
        (f (q n)-f p-b*(limitBase (q n)-limitBase p))/dist (q n) p|)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,abs_zero] using (h₁.sub h₂).abs
  have he (n : ℕ) :
      |(f (q n)-f p-a*(limitBase (q n)-limitBase p))/dist (q n) p -
        (f (q n)-f p-b*(limitBase (q n)-limitBase p))/dist (q n) p|=|a-b| := by
    have hh := hsharp n
    rw [← sub_div,show
      f (q n)-f p-a*(limitBase (q n)-limitBase p)-
        (f (q n)-f p-b*(limitBase (q n)-limitBase p))=(b-a)*(limitBase (q n)-limitBase p) by ring,
      abs_div,abs_mul,abs_of_pos hh.2,← hh.1,div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hh.2.ne',mul_one,
      abs_sub_comm]
  have hzero := ge_of_tendsto' hz (fun n => (he n).ge)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

def HasBaseDifferentiabilityChart : Prop :=
  ∀ (f : TowerLimit→ℝ) (K : ℝ≥0), LipschitzWith K f →
    ∀ᵐ p ∂limitLaw, ∃ a, HasBaseDifferential f p a

/-- If the base differential exists almost everywhere, its
coordinate dimension agrees with the Hausdorff dimension on every
positive-measure chart restriction. -/
theorem baseChart_dimension_of_exists (h : HasBaseDifferentiabilityChart)
    {f : TowerLimit→ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {E : Set TowerLimit}
    (hE : 0<limitLaw E) :
    dimH E=1 ∧ ∀ᵐ p ∂limitLaw, ∃! a, HasBaseDifferential f p a := by
  refine ⟨dimH_eq_one_of_positive_limitLaw hE,?_⟩
  filter_upwards [h f K hf] with p hp
  obtain ⟨a,ha⟩ := hp
  exact ⟨a,ha,fun _ hb => hasBaseDifferential_unique hb ha⟩

#print axioms hasBaseDifferential_unique
#print axioms baseChart_dimension_of_exists

end
end SparseBranching
