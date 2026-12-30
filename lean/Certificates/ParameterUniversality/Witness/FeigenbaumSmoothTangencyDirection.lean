import Witness.NormalSupportPropagation

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The right-branch data for the real Feigenbaum geometry. The
ordinary inverse is only demanded smooth away from the critical
value; no differentiability of the inverse at that value is used
for the localized tests. -/
structure TangencyRightBranch (F ψ : ℝ→ℝ) (a : ℝ) : Prop where
  scale_pos : 0 < a
  scale_lt_one : a < 1
  smoothF : ContDiff ℝ shapeSmoothOrder F
  critical_value : F 0=1
  right_endpoint : F 1= -a
  decreasing : StrictAntiOn F (Icc 0 1)
  branch_deriv : ∀ x ∈ Ioc 0 1, deriv F x < 0
  inverse_cont : ContinuousOn ψ (Icc (-a) 1)
  inverse_smooth_interior : ContDiffOn ℝ shapeSmoothOrder ψ (Ioo (-a) 1)
  inverse_data : ∀ y ∈ Icc (-a) 1, ψ y ∈ Icc 0 1 ∧ F (ψ y)=y

set_option maxHeartbeats 1800000 in
/-- The positive even powers of the Feigenbaum scale are in the
scaled invariant set and tend to zero. The images of one of them
give the specific regular orbit segment needed by the two tests. -/
theorem TangencyRightBranch.exists_regular_segment_in_scaled_set
    {F ψ : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    {K : Set ℝ} (hOne : 1 ∈ K) (hScale : MapsTo (fun x => -a*x) K K) (hDyn : MapsTo F K K) :
    ∃ x y z : ℝ, x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ 0 < x ∧ x < y ∧ y ∈ Ioo (-a) 1 ∧ z ∈ Ioo (-a) 1 ∧
      -y < z ∧ z < -x ∧ ψ y=x ∧ F y=z ∧ deriv F x≠0 := by
  have ha := R.scale_pos
  have ha₁ := R.scale_lt_one
  have hNear : ∀ᶠ x in 𝓝 (0:ℝ), x < a/2 ∧ a < F x ∧ F (F x) < -(a/2) := by
    have h₁ : ∀ᶠ x : ℝ in 𝓝 0, x < a/2 := gt_mem_nhds (half_pos ha)
    have h₂ : ∀ᶠ x : ℝ in 𝓝 0, a < F x := by
      change F ⁻¹' Ioi a ∈ 𝓝 (0:ℝ)
      apply R.smoothF.continuous.continuousAt.preimage_mem_nhds
      apply lt_mem_nhds
      rw [R.critical_value]
      exact ha₁
    have h₃ : ∀ᶠ x : ℝ in 𝓝 0, F (F x) < -(a/2) := by
      change (F ∘ F) ⁻¹' Iio (-(a/2)) ∈ 𝓝 (0:ℝ)
      apply (R.smoothF.continuous.comp R.smoothF.continuous).continuousAt.preimage_mem_nhds
      apply gt_mem_nhds
      change F (F 0) < -(a/2)
      rw [R.critical_value,R.right_endpoint]
      linarith only [ha]
    exact h₁.and (h₂.and h₃)
  let u (n : ℕ) := (a*a)^n
  have huK (n : ℕ) : u n ∈ K := by
    induction n with
    | zero => simpa [u] using hOne
    | succ n ih =>
      have hh := hScale (hScale ih)
      change -a*(-a*u n) ∈ K at hh
      have he : -a*(-a*u n)=u (n+1) := by dsimp [u]; rw [pow_succ]; ring
      rwa [he] at hh
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg ha.le ha.le)
      ((mul_lt_mul_of_pos_left ha₁ ha).trans_eq (mul_one a) |>.trans ha₁)
  obtain ⟨n,hn⟩ := (hu.eventually hNear).exists
  let x := u n
  let y := F x
  let z := F y
  have hx₀ : 0 < x := pow_pos (mul_pos ha ha) _
  have hx₁ : x < 1 := by linarith only [hn.1,ha₁]
  have haY : a < y := hn.2.1
  have hy₀ : 0 < y := ha.trans haY
  have hy₁ : y < 1 := (R.decreasing ⟨le_rfl,zero_le_one⟩ ⟨hx₀.le,hx₁.le⟩ hx₀).trans_eq R.critical_value
  have hz₀ : -a < z := by
    rw [←R.right_endpoint]
    exact R.decreasing ⟨hy₀.le,hy₁.le⟩ ⟨zero_le_one,le_rfl⟩ hy₁
  have hz₁ : z < -(a/2) := hn.2.2
  have hyI : y ∈ Ioo (-a) 1 := ⟨(neg_lt_zero.mpr ha).trans hy₀,hy₁⟩
  obtain ⟨hψy,hInv⟩ := R.inverse_data y (Ioo_subset_Icc_self hyI)
  have heq : ψ y=x :=
    R.decreasing.injOn hψy ⟨hx₀.le,hx₁.le⟩ hInv
  exact ⟨x,y,z,huK n,hDyn (huK n),hDyn (hDyn (huK n)),hx₀,
    (by linarith only [hn.1,ha,haY]),hyI,
    ⟨hz₀,by linarith only [hz₁,ha]⟩,
    by linarith only [hz₀,haY],by linarith only [hz₁,hn.1],heq,rfl,
    (R.branch_deriv _ ⟨hx₀,hx₁.le⟩).ne⟩

/-- From the right-branch and normal-support data, obtain the
positive smooth tangent field with either chosen strict sign.
The trial windows and the test bump are constructed in the
proof from the actual short orbit segment of the scaled set. -/
theorem TangencyRightBranch.exists_signed_smooth_tangency
    {F ψ : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    {K : Set ℝ} (hOne : 1 ∈ K) (hScale : MapsTo (fun x => -a*x) K K) (hDyn : MapsTo F K K)
    (ell : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hSupport : K⊆normalTestSupport ell)
    (hEq : ∀ f g, EqOn f g (Icc (-a) 1) → ell f=ell g)
    {v₀ b₀ : ℝ→ℝ} (hBase : PositiveOddDirection F ψ (Icc (-a) 1) v₀ b₀)
    (hTang : ∀ v b, PositiveOddDirection F ψ (Icc (-a) 1) v b → ell v=ell b)
    {d : ℝ} (hd : d≠0) :
    ∃ v b : ℝ→ℝ, PositiveOddDirection F ψ (Icc (-a) 1) v b ∧ ell (v-b)=0 ∧
      0 < d*ell (velocityBracket v b) := by
  obtain ⟨x,y,z,hxK,hyK,hzK,hx,hxy,hy,hz,hzy,hzx,hψy,hFy,hDer⟩ :=
    R.exists_regular_segment_in_scaled_set hOne hScale hDyn
  have hInv (t : ℝ) (ht : t ∈ Icc (-a) 1) : F (ψ t)=t ∧ 0 ≤ ψ t :=
    ⟨(R.inverse_data t ht).2,(R.inverse_data t ht).1.1⟩
  obtain ⟨xLo,xHi,yLo,yHi,Z,_,hyY,W⟩ := exists_oscillatory_windows_of_regular_segment
    R.smoothF R.inverse_cont R.inverse_smooth_interior hInv hx hxy hy hz hzy hzx hψy hFy hDer
  obtain ⟨t,ht,hK,htU,hDetect⟩ := hSupport hyK _ isOpen_Ioo hyY
  exact W.exists_signed_positive_direction isCompact_Icc
    ⟨1,⟨(neg_nonpos.mpr R.scale_pos.le).trans zero_le_one,le_rfl⟩⟩
    ell hEq ht hK htU hDetect hBase hTang hd

#print axioms TangencyRightBranch.exists_regular_segment_in_scaled_set
#print axioms TangencyRightBranch.exists_signed_smooth_tangency

end
end FeigenbaumTangency
