import NT.DynamicalSystems.InformationDimension.AddressLaw
import NT.DynamicalSystems.InformationDimension.StoppingCylinders

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ENNReal

namespace FOY
noncomputable section

def tailAddress (n : ℕ) (x : Address) : Address := fun j => x (n+j)

def prefixWord : ℕ → Address → List Bool
  | 0, _ => []
  | n+1, x => x 0 :: prefixWord n (tailAddress 1 x)

theorem tailAddress_succ (n : ℕ) (x : Address) :
    tailAddress n (tailAddress 1 x) = tailAddress (n+1) x := by
  funext i; simp only [tailAddress]; congr 1; omega

theorem prefixWord_length (n : ℕ) (x : Address) : (prefixWord n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [prefixWord,ih]

theorem prefixWord_append (n m : ℕ) (x : Address) :
    prefixWord (n+m) x = prefixWord n x ++ prefixWord m (tailAddress n x) := by
  induction n generalizing x with
  | zero =>
    have hz : tailAddress 0 x = x := funext fun _ => by simp [tailAddress]
    simp [prefixWord,hz]
  | succ n ih =>
    rw [Nat.succ_add,prefixWord,prefixWord,ih,tailAddress_succ]
    rfl

theorem prefixWord_congr {n : ℕ} {x y : Address} (h : ∀ i<n, x i=y i) :
    prefixWord n x = prefixWord n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [prefixWord,List.cons.injEq]
    refine ⟨h 0 (Nat.zero_lt_succ n),ih (fun i hi => ?_)⟩
    exact h (1+i) (by omega)

namespace Strips

variable (B : Strips)

def ratio : ℝ := exp (-min B.param.a₀ B.param.a₁)

theorem ratio_pos : 0 < B.ratio := exp_pos _

theorem ratio_lt_one : B.ratio < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_min B.param.a₀_pos B.param.a₁_pos))

theorem scale_le_ratio (i : Bool) : B.scale i ≤ B.ratio := by
  apply Real.exp_le_exp.mpr
  cases i
  · exact neg_le_neg (min_le_left _ _)
  · exact neg_le_neg (min_le_right _ _)

theorem span_le_ratio (w : List Bool) : B.span w ≤ B.ratio^w.length := by
  induction w with
  | nil => simp [span,cost]
  | cons i w ih =>
    simpa only [List.length_cons,pow_succ',span_cons] using
      mul_le_mul (B.scale_le_ratio i) ih (B.span_pos _).le B.ratio_pos.le

def stableApprox (n : ℕ) (x : Address) : ℝ := B.mapWord (prefixWord n x) 0

theorem stableApprox_mem (n : ℕ) (x : Address) : B.stableApprox n x ∈ Icc (0:ℝ) 1 :=
  B.mapWord_normalized (by simp) _

theorem stableApprox_measurable (n : ℕ) : Measurable (B.stableApprox n) :=
  (show UsesPast n (B.stableApprox n) from fun _ _ h =>
    congrArg (fun w => B.mapWord w 0) (prefixWord_congr h)).measurable

theorem stableApprox_decomp (n m : ℕ) (x : Address) :
    B.stableApprox (n+m) x = B.mapWord (prefixWord n x) (B.stableApprox m (tailAddress n x)) := by
  rw [stableApprox,prefixWord_append,B.mapWord_append]
  rfl

theorem stableApprox_cauchy (x : Address) : CauchySeq (fun n => B.stableApprox n x) := by
  apply cauchySeq_iff_le_tendsto_0.mpr
  refine ⟨fun n => B.ratio^n,fun n => pow_nonneg B.ratio_pos.le n,?_,
    tendsto_pow_atTop_nhds_zero_of_lt_one B.ratio_pos.le B.ratio_lt_one⟩
  intro n m N hn hm
  have hn' : n = N+(n-N) := by omega
  have hm' : m = N+(m-N) := by omega
  conv_lhs => rw [hn', B.stableApprox_decomp, hm', B.stableApprox_decomp]
  rw [Real.dist_eq,B.mapWord_difference,abs_mul,abs_of_pos (B.span_pos _)]
  have ha := B.stableApprox_mem (n-N) (tailAddress N x)
  have hb := B.stableApprox_mem (m-N) (tailAddress N x)
  have hdist : |B.stableApprox (n-N) (tailAddress N x) -
      B.stableApprox (m-N) (tailAddress N x)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩
  exact (mul_le_of_le_one_right (B.span_pos _).le hdist).trans
    (by simpa only [prefixWord_length] using B.span_le_ratio (prefixWord N x))

/-- Stable coding of an infinite past by the nested contraction images. -/
def stableCode (x : Address) : ℝ :=
  (cauchySeq_tendsto_of_complete (B.stableApprox_cauchy x)).choose

theorem stableApprox_tendsto (x : Address) :
    Tendsto (fun n => B.stableApprox n x) atTop (𝓝 (B.stableCode x)) :=
  (cauchySeq_tendsto_of_complete (B.stableApprox_cauchy x)).choose_spec

theorem stableCode_mem (x : Address) : B.stableCode x ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (B.stableApprox_tendsto x)
    (Eventually.of_forall fun n => B.stableApprox_mem n x)

theorem stableCode_measurable : Measurable B.stableCode :=
  measurable_of_tendsto_metrizable B.stableApprox_measurable (tendsto_pi_nhds.2 B.stableApprox_tendsto)

theorem mapWord_continuous (w : List Bool) : Continuous (B.mapWord w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih =>
    exact continuous_const.add (continuous_const.mul ih)

theorem stableCode_decomp (n : ℕ) (x : Address) :
    B.stableCode x = B.mapWord (prefixWord n x) (B.stableCode (tailAddress n x)) := by
  have hseq : Tendsto (fun m : ℕ => n+m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun j => ⟨j,fun m hm => by omega⟩
  have hL := (B.stableApprox_tendsto x).comp hseq
  have hR := ((B.mapWord_continuous (prefixWord n x)).tendsto _).comp
    (B.stableApprox_tendsto (tailAddress n x))
  exact tendsto_nhds_unique hL (by simpa only [Function.comp_def,B.stableApprox_decomp] using hR)

def stableLaw : Measure ℝ := B.param.addressLaw.map B.stableCode

instance : IsProbabilityMeasure B.stableLaw :=
  isProbabilityMeasure_map B.stableCode_measurable.aemeasurable

theorem stableLaw_supported : B.stableLaw (Icc (0:ℝ) 1) = 1 := by
  rw [stableLaw, Measure.map_apply B.stableCode_measurable measurableSet_Icc]
  have he : B.stableCode ⁻¹' Icc (0:ℝ) 1 = univ :=
    Set.eq_univ_of_forall B.stableCode_mem
  rw [he,measure_univ]

#print axioms stableCode_decomp
#print axioms stableLaw_supported

end Strips
end
end FOY
