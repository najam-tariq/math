import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFiberDerivative

namespace AutonomousStrange.BaseProjective

open Function Filter Set
open scoped Topology BigOperators
noncomputable section

/-- An angular derivative is a real derivative of a local lift centered at
the image of the point. -/
def HasAngularDerivAt (F : UnitAddCircle → UnitAddCircle) (x a : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g x=0 ∧ HasDerivAt g a x ∧
    ∀ᶠ y : ℝ in 𝓝 x, F (y:UnitAddCircle) = F (x:UnitAddCircle)+(g y:UnitAddCircle)

theorem HasAngularDerivAt.unique {F : UnitAddCircle → UnitAddCircle} {x a b : ℝ}
    (h₁ : HasAngularDerivAt F x a) (h₂ : HasAngularDerivAt F x b) : a=b := by
  obtain ⟨f,hf₀,hf,hfE⟩ := h₁
  obtain ⟨g,hg₀,hg,hgE⟩ := h₂
  have hC : ContinuousAt (fun y => |f y-g y|) x :=
    (hf.continuousAt.sub hg.continuousAt).abs
  have hSmall : ∀ᶠ y : ℝ in 𝓝 x, |f y-g y|<1 :=
    hC.eventually (gt_mem_nhds (by simp [hf₀,hg₀]))
  have hEq : g =ᶠ[𝓝 x] f := by
    filter_upwards [hfE,hgE,hSmall] with y h₁ h₂ hs
    have hc : (f y:UnitAddCircle)=(g y:UnitAddCircle) := add_left_cancel (h₁.symm.trans h₂)
    have h0 : ((f y-g y:ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,hc,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp h0
    have hr : (k:ℝ)=f y-g y := by simpa only [zsmul_eq_mul,mul_one] using hk
    have hi : |k|<1 := by exact_mod_cast (show |(k:ℝ)|<1 from hr.symm ▸ hs)
    have hk₀ : k=0 := by
      have hh := abs_lt.mp hi
      omega
    rw [hk₀,Int.cast_zero] at hr
    exact (sub_eq_zero.mp hr.symm).symm
  exact (hf.congr_of_eventuallyEq hEq).unique hg

theorem HasAngularDerivAt.comp {F G : UnitAddCircle→UnitAddCircle} {x y a b : ℝ}
    (hxy : G (x:UnitAddCircle)=(y:UnitAddCircle))
    (hF : HasAngularDerivAt F y b) (hG : HasAngularDerivAt G x a) :
    HasAngularDerivAt (F ∘ G) x (b*a) := by
  obtain ⟨f,hf₀,hf,hfE⟩ := hF
  obtain ⟨g,hg₀,hg,hgE⟩ := hG
  let q (z : ℝ) := y+g z
  have hqx : q x=y := by simp [q,hg₀]
  have hq : HasDerivAt q a x := hg.const_add y
  have hwp : Tendsto q (𝓝 x) (𝓝 y) := hqx ▸ hq.continuousAt
  refine ⟨fun z => f (q z),by change f (q x)=0; rw [hqx,hf₀],hf.comp_of_eq x hq hqx.symm,?_⟩
  filter_upwards [hgE, hwp.eventually hfE] with z hGz hFz
  have hz : G (z:UnitAddCircle)=(q z:UnitAddCircle) := by
    rw [hGz,hxy]
    change (y:UnitAddCircle)+(g z:UnitAddCircle)=((y+g z:ℝ):UnitAddCircle)
    rw [AddCircle.coe_add]
  simpa only [Function.comp_def,hz,hxy] using hFz

theorem fiberJacobian_pos (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    0 < fiberJacobian p θ n x := by
  exact inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (orbitCurve_ne p θ n x)))

theorem fiberJacobian_hasAngularDeriv (p : Parameter) (θ : UnitAddCircle) (n : ℕ) (x : ℝ) :
    HasAngularDerivAt (iterFiber p θ n) x (fiberJacobian p θ n x) :=
  iterFiber_local_derivative p θ n x

theorem iterFiber_add (p : Parameter) (θ : UnitAddCircle) (i j : ℕ) :
    iterFiber p θ (i+j) = iterFiber p (phaseOrbit p θ i) j ∘ iterFiber p θ i := by
  funext φ
  have he : (((baseReturn p)^[i]) (θ,φ)) = (phaseOrbit p θ i,iterFiber p θ i φ) :=
    Prod.ext (baseReturn_first_iterate p (θ,φ) i) rfl
  conv_lhs => rw [iterFiber,Nat.add_comm i j,iterate_add_apply,he]
  rfl

/-- The derivative at the full iterate splits at any point along the orbit;
the intermediate angular representative can be any real lift. -/
theorem fiberJacobian_mul (p : Parameter) (θ : UnitAddCircle) (i j : ℕ) (x y : ℝ)
    (hxy : iterFiber p θ i (x:UnitAddCircle)=(y:UnitAddCircle)) :
    fiberJacobian p θ (i+j) x =
      fiberJacobian p (phaseOrbit p θ i) j y * fiberJacobian p θ i x := by
  have h:= (fiberJacobian_hasAngularDeriv p (phaseOrbit p θ i) j y).comp hxy
      (fiberJacobian_hasAngularDeriv p θ i x)
  rw [← iterFiber_add] at h
  exact (fiberJacobian_hasAngularDeriv p θ (i+j) x).unique h

/-- A nonpositive log rate controls every subsegment of the sequence at once. -/
theorem eventually_log_segments_le {A : ℕ→ℝ} {rate : ℝ}
    (hRate : rate≤0) (hA : Tendsto (fun n : ℕ => A n/(n:ℝ)) atTop (𝓝 rate))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, i≤j → j≤n → A j-A i≤ε*(n:ℝ) := by
  let δ : ℝ := ε/4
  have hδ : 0<δ := by positivity
  have hClose := Metric.tendsto_nhds.mp hA δ hδ
  have hErr : ∀ᶠ k : ℕ in atTop, |A k-rate*(k:ℝ)| ≤ δ*(k:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),hClose] with k hk h
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    have he : A k-rate*(k:ℝ) = (A k/(k:ℝ)-rate)*(k:ℝ) := by field_simp
    rw [he,abs_mul,abs_of_pos hkR]
    rw [Real.dist_eq] at h
    exact mul_le_mul_of_nonneg_right h.le hkR.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hErr
  let M := ∑ k ∈ Finset.range N, |A k-rate*(k:ℝ)|
  have hM : 0≤M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAll (k : ℕ) : |A k-rate*(k:ℝ)| ≤ M+δ*(k:ℝ) := by
    by_cases hk : N≤k
    · exact (hN k hk).trans (le_add_of_nonneg_left hM)
    · have hm := Finset.single_le_sum (f := fun k : ℕ => |A k-rate*(k:ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hk))
      exact hm.trans (le_add_of_nonneg_right (by positivity))
  have hBig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4*M/ε)
  filter_upwards [hBig] with n hn i j hij hjn
  have hij' : (i:ℝ)≤j := by exact_mod_cast hij
  have hin' : (i:ℝ)≤n := by exact_mod_cast hij.trans hjn
  have hjn' : (j:ℝ)≤n := by exact_mod_cast hjn
  have hE := (div_le_iff₀ hε).mp hn
  have hNeg : rate*((j:ℝ)-(i:ℝ))≤0 := mul_nonpos_of_nonpos_of_nonneg hRate (sub_nonneg.mpr hij')
  have hI := ((neg_abs_le (A i-rate*i)).trans' (neg_le_neg (hAll i)))
  have hJ := (le_abs_self (A j-rate*j)).trans (hAll j)
  have hB₁ := mul_le_mul_of_nonneg_left hin' hδ.le
  have hB₂ := mul_le_mul_of_nonneg_left hjn' hδ.le
  unfold δ at hI hJ hB₁ hB₂
  nlinarith only [hE,hNeg,hI,hJ,hB₁,hB₂]

/-- If the log norm of the initial vector has a nonnegative limiting rate,
every fiber derivative segment inside the first n iterates is at most
exp(εn) for all sufficiently large n, uniformly over the segment. -/
theorem eventually_fiberJacobian_segments_le (p : Parameter) (θ : UnitAddCircle) (x : ℝ)
    {L : ℝ} (hL : 0≤L) (hG : growthLimit p θ (unitVector x) L) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, i≤j → j≤n → ∀ y : ℝ,
      iterFiber p θ i (x:UnitAddCircle)=(y:UnitAddCircle) →
      fiberJacobian p (phaseOrbit p θ i) (j-i) y ≤ Real.exp (ε*(n:ℝ)) := by
  have hs := eventually_log_segments_le
    (show -2*L≤0 by nlinarith only [hL]) (fiber_log_jacobian_tendsto p θ x L hG) hε
  refine hs.mono fun n hn i j hij hjn y hxy => ?_
  have hJ := fiberJacobian_mul p θ i (j-i) x y hxy
  rw [Nat.add_sub_of_le hij] at hJ
  have h := hn i j hij hjn
  have hP := fiberJacobian_pos p (phaseOrbit p θ i) (j-i) y
  have hI := fiberJacobian_pos p θ i x
  rw [hJ,Real.log_mul hP.ne' hI.ne',add_sub_cancel_right] at h
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.mpr h

#print axioms HasAngularDerivAt.unique
#print axioms HasAngularDerivAt.comp
#print axioms fiberJacobian_mul
#print axioms eventually_log_segments_le
#print axioms eventually_fiberJacobian_segments_le

end
end AutonomousStrange.BaseProjective
