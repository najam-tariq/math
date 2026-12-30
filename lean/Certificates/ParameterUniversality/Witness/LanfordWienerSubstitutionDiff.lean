import Witness.LanfordWienerDifferential

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section

private def wienerCoeffLinear (n : ℕ) : WienerCoeffs →ₗ[ℝ] ℝ where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wienerCoeffCLM (n : ℕ) : WienerCoeffs →L[ℝ] ℝ :=
  (wienerCoeffLinear n).mkContinuous 1 (fun f => by
    simpa only [wienerCoeffLinear,LinearMap.coe_mk,AddHom.coe_mk,one_mul,Real.norm_eq_abs]
      using wiener_abs_coeff_le f n)

@[simp] theorem wienerCoeffCLM_apply (n : ℕ) (f : WienerCoeffs) : wienerCoeffCLM n f=f n := rfl

def wienerPowDifferential (Z : WienerCoeffs) : ℕ → (WienerCoeffs →L[ℝ] WienerCoeffs)
  | 0 => 0
  | n+1 => (((n+1:ℕ):ℝ) • wienerMulCLM (wienerPow Z n))

theorem wienerPow_hasFDerivAt_all (Z : WienerCoeffs) (n : ℕ) :
    HasFDerivAt (fun z => wienerPow z n) (wienerPowDifferential Z n) Z := by
  cases n with
  | zero => exact hasFDerivAt_const _ _
  | succ n => exact wienerPow_hasFDerivAt Z n

private def wienerPowRate (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ((n+1:ℕ):ℝ)*R^n

private theorem wienerPowRate_summable {R : ℝ} (hR : 0≤R) (hR₁ : R<1) :
    Summable (wienerPowRate R) := by
  apply (summable_nat_add_iff 1).mp
  have h := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1
    (show ‖R‖<1 by simpa only [Real.norm_eq_abs,abs_of_nonneg hR])
  have hg := summable_geometric_of_lt_one hR hR₁
  simpa only [wienerPowRate,Nat.cast_add,Nat.cast_one,add_mul,pow_one,one_mul] using h.add hg

private theorem wienerPowDifferential_norm_le {Z : WienerCoeffs} {R : ℝ} (h : ‖Z‖≤R) (n : ℕ) :
    ‖wienerPowDifferential Z n‖≤wienerPowRate R n := by
  cases n with
  | zero => simp [wienerPowDifferential,wienerPowRate]
  | succ n => exact wienerPow_derivative_norm_le h n

abbrev WienerPair := WienerCoeffs×WienerCoeffs

private def wienerTerm (n : ℕ) (p : WienerPair) : WienerCoeffs :=
  p.1 n • wienerPow p.2 n

private def wienerTermDifferential (p : WienerPair) (n : ℕ) : WienerPair →L[ℝ] WienerCoeffs :=
  ((wienerCoeffCLM n).comp (ContinuousLinearMap.fst ℝ WienerCoeffs WienerCoeffs)).smulRight
      (wienerPow p.2 n) +
    p.1 n • ((wienerPowDifferential p.2 n).comp (ContinuousLinearMap.snd ℝ WienerCoeffs WienerCoeffs))

@[simp] private theorem wienerTermDifferential_apply (p : WienerPair) (n : ℕ) (v : WienerPair) :
    wienerTermDifferential p n v=
      v.1 n • wienerPow p.2 n+p.1 n • wienerPowDifferential p.2 n v.2 := rfl

private theorem wienerTerm_hasFDerivAt (p : WienerPair) (n : ℕ) :
    HasFDerivAt (wienerTerm n) (wienerTermDifferential p n) p := by
  have hC := ((wienerCoeffCLM n).comp (ContinuousLinearMap.fst ℝ WienerCoeffs WienerCoeffs)).hasFDerivAt (x:=p)
  have hP := (wienerPow_hasFDerivAt_all p.2 n).comp p
    (ContinuousLinearMap.snd ℝ WienerCoeffs WienerCoeffs).hasFDerivAt
  have hh := hC.smul hP
  convert hh using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [add_comm]

private theorem wienerTermDifferential_norm_le (p : WienerPair) {B R : ℝ}
    (hB : ‖p.1‖≤B) (hR : ‖p.2‖≤R) (n : ℕ) :
    ‖wienerTermDifferential p n‖≤R^n+B*wienerPowRate R n := by
  have hB0 : 0≤B := (norm_nonneg _).trans hB
  have hR0 : 0≤R := (norm_nonneg _).trans hR
  have hRate0 : 0≤wienerPowRate R n := by
    cases n <;> simp only [wienerPowRate] <;> positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [wienerTermDifferential_apply]
  have hPow : ‖wienerPow p.2 n‖≤R^n :=
    (wienerPow_norm_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hR n)
  have hD := (wienerPowDifferential p.2 n).le_opNorm v.2
  have hDV : ‖wienerPowDifferential p.2 n v.2‖≤wienerPowRate R n*‖v‖ :=
    hD.trans (mul_le_mul (wienerPowDifferential_norm_le hR n) (norm_snd_le v)
      (norm_nonneg _) hRate0)
  have hV : |v.1 n|≤‖v‖ := (wiener_abs_coeff_le v.1 n).trans (norm_fst_le v)
  have hp : |p.1 n|≤B := (wiener_abs_coeff_le p.1 n).trans hB
  calc
    _ ≤ ‖v.1 n • wienerPow p.2 n‖+‖p.1 n • wienerPowDifferential p.2 n v.2‖ := norm_add_le _ _
    _ ≤ ‖v‖*R^n+B*(wienerPowRate R n*‖v‖) := by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul hV hPow (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hp hDV (norm_nonneg _) hB0)
    _ = _ := by ring

/-- A termwise Fréchet derivative of the actual infinite
coefficient-space substitution. The common summable
majorant is on a neighborhood, not just at its center. -/
def wienerCompDifferential (p : WienerPair) : WienerPair →L[ℝ] WienerCoeffs :=
  ∑' n, wienerTermDifferential p n

theorem wienerComp_hasFDerivAt (p : WienerPair) (hp : ‖p.2‖<1) :
    HasFDerivAt (fun x : WienerPair => wienerComp x.1 x.2) (wienerCompDifferential p) p := by
  let R := (‖p.2‖+1)/2
  let δ := R-‖p.2‖
  let B := ‖p.1‖+δ
  let U := Metric.ball p δ
  have hδ : 0<δ := by dsimp [δ,R]; linarith
  have hR₀ : 0≤R := by dsimp [R]; positivity
  have hR₁ : R<1 := by dsimp [R]; linarith
  have hBounds (x : WienerPair) (hx : x∈U) : ‖x.1‖≤B ∧ ‖x.2‖≤R := by
    have hxD : ‖x-p‖<δ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hx
    have h1 := (norm_fst_le (x-p)).trans_lt hxD
    have h2 := (norm_snd_le (x-p)).trans_lt hxD
    have h1' : ‖x.1‖≤‖x.1-p.1‖+‖p.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.1-p.1) p.1
    have h2' : ‖x.2‖≤‖x.2-p.2‖+‖p.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.2-p.2) p.2
    change ‖x.1-p.1‖<δ at h1
    change ‖x.2-p.2‖<δ at h2
    exact ⟨by dsimp [B]; linarith only [h1,h1'],by dsimp [δ] at h2; linarith only [h2,h2']⟩
  have hs : Summable (fun n : ℕ => R^n+B*wienerPowRate R n) :=
    (summable_geometric_of_lt_one hR₀ hR₁).add ((wienerPowRate_summable hR₀ hR₁).mul_left B)
  have hRef := Metric.mem_ball_self (x:=p) hδ
  exact hasFDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball Metric.isPreconnected_ball
    (fun n x _ => wienerTerm_hasFDerivAt x n)
    (fun n x hx => wienerTermDifferential_norm_le x (hBounds x hx).1 (hBounds x hx).2 n)
    hRef (wienerComp_terms_norm_summable p.1 p.2 hp.le).of_norm hRef

private theorem wienerPow_continuous (n : ℕ) :
    Continuous (fun z : WienerCoeffs => wienerPow z n) :=
  continuous_iff_continuousAt.mpr fun z => (wienerPow_hasFDerivAt_all z n).continuousAt

private theorem wienerPowDifferential_continuous (n : ℕ) :
    Continuous (fun z : WienerCoeffs => wienerPowDifferential z n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    exact (wienerMulCLM.continuous.comp (wienerPow_continuous n)).const_smul _

private theorem wienerTermDifferential_continuous (n : ℕ) :
    Continuous (fun p : WienerPair => wienerTermDifferential p n) := by
  let C := (wienerCoeffCLM n).comp (ContinuousLinearMap.fst ℝ WienerCoeffs WienerCoeffs)
  let S := ContinuousLinearMap.snd ℝ WienerCoeffs WienerCoeffs
  have hPow : Continuous (fun p : WienerPair => wienerPow p.2 n) :=
    (wienerPow_continuous n).comp continuous_snd
  have hA := (ContinuousLinearMap.smulRightL ℝ WienerPair WienerCoeffs C).continuous.comp hPow
  have hB : Continuous (fun p : WienerPair => (wienerPowDifferential p.2 n).comp S) :=
    ((wienerPowDifferential_continuous n).comp continuous_snd).clm_comp_const S
  exact hA.add (C.continuous.smul hB)

/-- The actual substitution differential is continuous in
operator norm inside the disk of absolute convergence. -/
theorem wienerCompDifferential_continuousAt (p : WienerPair) (hp : ‖p.2‖<1) :
    ContinuousAt wienerCompDifferential p := by
  let R := (‖p.2‖+1)/2
  let δ := R-‖p.2‖
  let B := ‖p.1‖+δ
  let U := Metric.ball p δ
  have hδ : 0<δ := by dsimp [δ,R]; linarith
  have hR₀ : 0≤R := by dsimp [R]; positivity
  have hR₁ : R<1 := by dsimp [R]; linarith
  have hBounds (x : WienerPair) (hx : x∈U) : ‖x.1‖≤B ∧ ‖x.2‖≤R := by
    have hxD : ‖x-p‖<δ := by simpa [U,Metric.mem_ball,dist_eq_norm] using hx
    have h1 := (norm_fst_le (x-p)).trans_lt hxD
    have h2 := (norm_snd_le (x-p)).trans_lt hxD
    have h1' : ‖x.1‖≤‖x.1-p.1‖+‖p.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.1-p.1) p.1
    have h2' : ‖x.2‖≤‖x.2-p.2‖+‖p.2‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x.2-p.2) p.2
    change ‖x.1-p.1‖<δ at h1
    change ‖x.2-p.2‖<δ at h2
    exact ⟨by dsimp [B]; linarith only [h1,h1'],by dsimp [δ] at h2; linarith only [h2,h2']⟩
  have hs : Summable (fun n : ℕ => R^n+B*wienerPowRate R n) :=
    (summable_geometric_of_lt_one hR₀ hR₁).add ((wienerPowRate_summable hR₀ hR₁).mul_left B)

  have h : ContinuousOn wienerCompDifferential U := continuousOn_tsum
    (fun n => (wienerTermDifferential_continuous n).continuousOn) hs
    (fun n x hx => wienerTermDifferential_norm_le x (hBounds x hx).1 (hBounds x hx).2 n)
  exact (h p (Metric.mem_ball_self hδ)).continuousAt (Metric.ball_mem_nhds _ hδ)

theorem wienerComp_hasStrictFDerivAt (p : WienerPair) (hp : ‖p.2‖<1) :
    HasStrictFDerivAt (fun x : WienerPair => wienerComp x.1 x.2) (wienerCompDifferential p) p := by
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt _ (wienerCompDifferential_continuousAt p hp)
  filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_snd : Continuous (Prod.snd : WienerPair → WienerCoeffs)))
    continuous_const).mem_nhds hp] with q hq
  exact wienerComp_hasFDerivAt q hq

#print axioms wienerComp_hasStrictFDerivAt

/-- The derivative of a coefficient series evaluated strictly
inside the coefficient disk. The formal coefficient sequence
itself need not be absolutely summable on the boundary. -/
def wienerCompInnerDerivative (H Z : WienerCoeffs) : WienerCoeffs :=
  ∑' n : ℕ, ((((n+1:ℕ):ℝ)*H (n+1)) • wienerPow Z n)

theorem wienerCompInnerDerivative_terms_norm_summable
    (H Z : WienerCoeffs) (hZ : ‖Z‖<1) :
    Summable (fun n : ℕ => ‖(((n+1:ℕ):ℝ)*H (n+1)) • wienerPow Z n‖) := by
  have hs := (summable_nat_add_iff 1).mpr (wienerPowRate_summable (norm_nonneg Z) hZ)
  have h := hs.mul_left ‖H‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ)),wienerPowRate]
  have ha := wiener_abs_coeff_le H (n+1)
  have hn := wienerPow_norm_le Z n
  calc
    _ ≤ (((n+1:ℕ):ℝ)*‖H‖)*‖Z‖^n := mul_le_mul
      (mul_le_mul_of_nonneg_left ha (by positivity)) hn (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The differentiated infinite substitution, in the form
used by the coefficient-column estimates. -/
theorem wienerCompDifferential_apply (p v : WienerPair) (hp : ‖p.2‖<1) :
    wienerCompDifferential p v =
      wienerComp v.1 p.2+wienerMul (wienerCompInnerDerivative p.1 p.2) v.2 := by
  let g₁ := fun n : ℕ => v.1 n • wienerPow p.2 n
  let g₂ := fun n : ℕ => p.1 n • wienerPowDifferential p.2 n v.2
  let t := fun n : ℕ => (((n+1:ℕ):ℝ)*p.1 (n+1)) • wienerPow p.2 n
  have hs₁ : Summable g₁ := (wienerComp_terms_norm_summable v.1 p.2 hp.le).of_norm
  have hts : Summable t := (wienerCompInnerDerivative_terms_norm_summable p.1 p.2 hp).of_norm
  let L := wienerMulCLM.flip v.2
  have h₂eq (n : ℕ) : g₂ (n+1)=L (t n) := by
    change p.1 (n+1) • (((n+1:ℕ):ℝ) • wienerMul (wienerPow p.2 n) v.2) =
      wienerMul ((((n+1:ℕ):ℝ)*p.1 (n+1)) • wienerPow p.2 n) v.2
    rw [wienerMul_smul_left,smul_smul,mul_comm ((n+1:ℕ):ℝ)]
  have h₂sum : Summable g₂ := by
    apply (summable_nat_add_iff 1).mp
    simpa only [h₂eq] using (L.summable hts)
  have hTD : Summable (fun n => ‖wienerTermDifferential p n‖) := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg p.2) hp).add
      ((wienerPowRate_summable (norm_nonneg p.2) hp).mul_left ‖p.1‖)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (wienerTermDifferential_norm_le p le_rfl le_rfl) hs
  have hApply := (ContinuousLinearMap.apply ℝ WienerCoeffs v).map_tsum hTD.of_norm
  change wienerCompDifferential p v = _ at hApply
  rw [hApply]
  change (∑' n, (g₁ n+g₂ n))=_
  rw [hs₁.tsum_add h₂sum,h₂sum.tsum_eq_zero_add]
  have hz : g₂ 0=0 := by simp [g₂,wienerPowDifferential]
  rw [hz,zero_add]
  simp_rw [h₂eq]
  rw [←L.map_tsum hts]
  rfl

#print axioms wienerComp_hasFDerivAt
#print axioms wienerCompDifferential_apply

end
end FeigenbaumTangency
