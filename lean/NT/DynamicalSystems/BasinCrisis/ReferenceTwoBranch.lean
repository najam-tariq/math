import NT.DynamicalSystems.BasinCrisis.FullBasinFromPlaqueFractions
import NT.DynamicalSystems.BasinCrisis.NoRotationFactor

namespace BasinCrisis

open Set Function Real
open scoped Topology BasinCrisis
noncomputable section

def secondQuarterBranch (k : ℕ) : ℝ :=
  (3:ℝ)/4-1/(2*(4*(k:ℝ)+1))

theorem secondQuarterBranch_base (k : ℕ) : (4*k+1) • (secondQuarterBranch k:Circle)=quarter := by
  unfold quarter
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul]
  have hk : (4*(k:ℝ)+1)≠0 := by positivity
  have he : ((4*k+1:ℕ):ℝ)*secondQuarterBranch k=3*(k:ℝ)+1/4 := by
    push_cast
    unfold secondQuarterBranch
    field_simp [hk]
    ring
  have h0 : ((3*(k:ℝ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨3*(k:ℤ),by simp [zsmul_eq_mul]⟩
  rw [he,AddCircle.coe_add,h0,zero_add]

theorem referenceAngleLift_projects (δ ν x θ : ℝ) :
    (referenceAngleLift δ ν x θ:Circle)=angle δ ν (x:Circle) (θ:Circle) := by
  simp only [referenceAngleLift,angle,AddCircle.coe_add,sin1_coe_all,sin2_coe_all,cos1_coe_all]
  abel

private theorem circle_nearest_phase (a : ℝ) (y : Circle) :
    ∃ b : ℝ, (b:Circle)=y ∧ |a-b|=dist (a:Circle) y := by
  obtain ⟨t,ht : (t:Circle)=y⟩ := QuotientAddGroup.mk_surjective y
  let j := round (a-t)
  let b := t+(j:ℝ)
  have h0 : (((j:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
  refine ⟨b,?_,?_⟩
  · rw [show b=t+(j:ℝ) by rfl,AddCircle.coe_add,h0,add_zero,ht]
  · rw [←ht,dist_eq_norm,←AddCircle.coe_sub,AddCircle.norm_eq]
    simp only [inv_one,one_mul,mul_one,b,j]
    congr 1
    ring

theorem angle_phase_distance_bound {δ : ℝ} (hδ : 0≤δ) (ν x : ℝ) (θ φ : Circle) :
    dist (angle δ ν (x:Circle) θ) (angle δ ν (x:Circle) φ)≤(1+2*δ)*dist θ φ := by
  obtain ⟨a,ha : (a:Circle)=θ⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨b,hb,h⟩ := circle_nearest_phase a φ
  rw [←ha,←hb,←referenceAngleLift_projects,←referenceAngleLift_projects]
  have hD (u v : ℝ) : dist (u:Circle) (v:Circle)≤|u-v| := by
    rw [dist_eq_norm,←AddCircle.coe_sub,←Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  exact (hD _ _).trans ((referenceAngleLift_phase_variation hδ ν x a b).trans_eq (by rw [h,hb,ha]))

/-- The repelling phase on the fixed quarter sheet can be
chosen with a real lift in the right half of the sine wave. -/
theorem quarter_repelling_phase {δ ν : ℝ} (hδ : 0<δ) (hν : 0<ν) (hν₂ : ν<δ/(4*π)) :
    ∃ ρ : ℝ, ρ∈Ioo (-(1/4:ℝ)) 0 ∧ sin (2*π*ρ)=-(2*π*ν/δ) ∧
      0<cos (2*π*ρ) ∧ referenceAngleLift δ ν (1/4) ρ=ρ ∧
      referenceAngleLift δ ν (3/4) ρ=ρ+2*ν := by
  let a := -(2*π*ν/δ)
  have hπ : 0<2*π := by positivity
  have hνa := (lt_div_iff₀ (by positivity : 0<4*π)).mp hν₂
  have hHalf : 2*π*ν/δ<1/2 := (div_lt_iff₀ hδ).mpr (by nlinarith only [hνa])
  have hLow : -1<a := by dsimp [a]; linarith only [hHalf]
  have hHigh : a<1 := by
    have h := div_nonneg (mul_nonneg hπ.le hν.le) hδ.le
    dsimp [a]; linarith only [h]
  let ρ := arcsin a/(2*π)
  have hArg : 2*π*ρ=arcsin a := by
    dsimp [ρ]
    rw [mul_div_cancel₀ _ hπ.ne']
  have hs : sin (2*π*ρ)=a := by rw [hArg,sin_arcsin hLow.le hHigh.le]
  have hCos : 0<cos (2*π*ρ) := by
    rw [hArg]
    exact cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.mpr hLow,arcsin_lt_pi_div_two.mpr hHigh⟩
  have hMul : δ/(2*π)*a= -ν := by
    dsimp [a]
    field_simp [hπ.ne',hδ.ne']
  have hRho : ρ∈Ioo (-(1/4:ℝ)) 0 := by
    constructor
    · apply (lt_div_iff₀ hπ).mpr
      have hh := neg_pi_div_two_lt_arcsin.mpr hLow
      linarith only [hh]
    · apply (div_lt_iff₀ hπ).mpr
      rw [zero_mul]
      exact arcsin_lt_zero.mpr (neg_neg_of_pos (div_pos (mul_pos hπ hν) hδ))
  refine ⟨ρ,hRho,hs,hCos,?_,?_⟩
  · unfold referenceAngleLift
    rw [show 2*π*(1/4)=π/2 by ring,show 4*π*(1/4)=π by ring,
      sin_pi_div_two,sin_pi,one_mul,zero_mul,add_zero,hs,hMul]
    ring
  · unfold referenceAngleLift
    rw [show 2*π*(3/4)=π/2+π by ring,show 4*π*(3/4)=π+2*π by ring,
      sin_add_pi, sin_pi_div_two]
    rw [sin_add_two_pi,sin_pi,zero_mul,add_zero,hs,neg_one_mul,mul_neg,hMul]
    ring

private theorem central_translate (a p : ℝ) :
    ∃ u : ℝ, u∈Ico (a+1/2) (a+3/2) ∧ (u:Circle)=(p:Circle) := by
  let j := ⌈a+1/2-p⌉
  have hj₁ := Int.le_ceil (a+1/2-p)
  have hj₂ := Int.ceil_lt_add_one (a+1/2-p)
  have h0 : (((j:ℤ):ℝ):Circle)=0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨j,by simp [zsmul_eq_mul]⟩
  exact ⟨p+(j:ℝ),⟨by dsimp [j]; linarith only [hj₁],by dsimp [j]; linarith only [hj₂]⟩,
    by rw [AddCircle.coe_add,h0,add_zero]⟩

set_option maxHeartbeats 1600000 in
theorem reference_two_branch_phase_margin_on    {δ ν : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (ρ : ℝ) (hOpp : referenceAngleLift δ ν (3/4) ρ=ρ+2*ν)
    (k : ℕ) (hk : 321≤k) (a : ℝ) (θ : ℝ→Circle)
    (hSlope : ∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
      dist (θ x) (θ y)≤(δ/320)*|x-y|)
    {u v : ℝ} (hu : u∈Ico (a+1/2) (a+3/2)) (hv : v∈Ico (a+1/2) (a+3/2))
    (hvQ : (v:Circle)=(secondQuarterBranch k:Circle)) :
    ν/4≤dist (θ u) (ρ:Circle) ∨ ν/2≤dist (angle δ ν (v:Circle) (θ v)) (ρ:Circle) := by
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  have hu' : u∈Ioo a (a+2) := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hv' : v∈Ioo a (a+2) := ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have huv : |u-v|≤1 := abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩
  have hPhase := (hSlope u (Ioo_subset_Icc_self hu') v (Ioo_subset_Icc_self hv')).trans
    (mul_le_mul_of_nonneg_left huv (by positivity : 0≤δ/320))
  have hK : (321:ℝ)≤k := by exact_mod_cast hk
  have hM : 0<4*(k:ℝ)+1 := by positivity
  have hνL : δ≤(8*π)*ν := by
    have hh := (div_le_iff₀ (by positivity : 0<8*π)).mp hν
    linarith only [hh,mul_comm (8*π) ν]
  have hδL : δ≤32*ν := by nlinarith only [hνL,mul_le_mul_of_nonneg_right pi_lt_four.le hν₀.le]
  have hVar : 3*δ*|secondQuarterBranch k-3/4|≤ν/4 := by
    rw [secondQuarterBranch,sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity : 0≤1/(2*(4*(k:ℝ)+1)))]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<2*(4*(k:ℝ)+1))).mpr
    have hB : 0≤ν*((k:ℝ)-321) := mul_nonneg hν₀.le (sub_nonneg.mpr hK)
    nlinarith only [hB,hδL,hν₀]
  have hIdeal : dist (referenceAngleLift δ ν (3/4) ρ:Circle) (ρ:Circle)=2*ν := by
    rw [hOpp,dist_eq_norm,←AddCircle.coe_sub,add_sub_cancel_left]
    have hUp : 2*ν≤1/2 := by
      have hh := (lt_div_iff₀ (by positivity : 0<4*π)).mp hν'
      nlinarith only [hh,hδ',hν₀, mul_nonneg hν₀.le (sub_nonneg.mpr pi_gt_three.le)]
    have hp := (AddCircle.norm_coe_eq_abs_iff (p:=1) (x:=2*ν) one_ne_zero).2
      (by simpa only [abs_one,abs_of_nonneg (show 0≤2*ν by positivity)] using hUp)
    exact hp.trans (abs_of_nonneg (by positivity))
  have hShift : dist (angle δ ν (v:Circle) (ρ:Circle)) (ρ:Circle)≥2*ν-ν/4 := by
    have hh : dist (referenceAngleLift δ ν (secondQuarterBranch k) ρ:Circle)
        (referenceAngleLift δ ν (3/4) ρ:Circle)≤ν/4 := by
      rw [dist_eq_norm,←AddCircle.coe_sub]
      exact (show ‖((referenceAngleLift δ ν (secondQuarterBranch k) ρ-
          referenceAngleLift δ ν (3/4) ρ:ℝ):Circle)‖≤|referenceAngleLift δ ν (secondQuarterBranch k) ρ-
          referenceAngleLift δ ν (3/4) ρ| by
        rw [←Real.norm_eq_abs]
        exact QuotientAddGroup.norm_mk_le_norm).trans
        ((referenceAngleLift_x_variation hδ.le ν _ _ ρ).trans hVar)
    rw [referenceAngleLift_projects,←hvQ] at hh
    have hTri := dist_triangle (referenceAngleLift δ ν (3/4) ρ:Circle)
      (angle δ ν (v:Circle) (ρ:Circle)) (ρ:Circle)
    rw [hIdeal,dist_comm _ (angle δ ν (v:Circle) (ρ:Circle))] at hTri
    linarith only [hTri,hh]
  by_cases h : ν/4≤dist (θ u) (ρ:Circle)
  · exact Or.inl h
  · have hClose : dist (θ v) (ρ:Circle)≤ν/2 := by
      have ht := dist_triangle (θ v) (θ u) (ρ:Circle)
      rw [dist_comm (θ v) (θ u)] at ht
      linarith only [ht,hPhase,hδL,not_le.mp h,hν₀]
    have hErr := (angle_phase_distance_bound hδ.le ν v (θ v) (ρ:Circle)).trans
      (mul_le_mul_of_nonneg_left hClose (by positivity))
    have hTri := dist_triangle (angle δ ν (v:Circle) (ρ:Circle))
      (angle δ ν (v:Circle) (θ v)) (ρ:Circle)
    rw [dist_comm (angle δ ν (v:Circle) (ρ:Circle)) (angle δ ν (v:Circle) (θ v))] at hTri
    have hProd : 0≤(1/8-δ)*ν := mul_nonneg (sub_nonneg.mpr hδ') hν₀.le
    exact Or.inr (by nlinarith only [hTri,hErr,hShift,hProd,hν₀])

set_option maxHeartbeats 1600000 in
/-- The two actual reference crossings over a length-two
plaque avoid the repelling phase with a strict margin, at
the fixed quarter sheet or at the next image of its second
branch. This is the finite angular part of accessibility. -/
theorem reference_two_branch_phase_margin_at
    {δ ν : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (ρ : ℝ) (hOpp : referenceAngleLift δ ν (3/4) ρ=ρ+2*ν)
    (k : ℕ) (hk : 321≤k) (a : ℝ) (θ : ℝ→Circle)
    (hSlope : ∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
      dist (θ x) (θ y)≤(δ/320)*|x-y|) :
    ∃ (u v : ℝ),
      u∈Ioo a (a+2) ∧ v∈Ioo a (a+2) ∧ (u:Circle)=quarter ∧
      (4*k+1) • (v:Circle)=quarter ∧
      (ν/4≤dist (θ u) (ρ:Circle) ∨ ν/2≤dist (angle δ ν (v:Circle) (θ v)) (ρ:Circle)) := by
  obtain ⟨u,hu,huQ⟩ := central_translate a (1/4)
  obtain ⟨v,hv,hvQ⟩ := central_translate a (secondQuarterBranch k)
  have hu' : u∈Ioo a (a+2) := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hv' : v∈Ioo a (a+2) := ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  exact ⟨u,v,hu',hv',huQ,hvQ.symm ▸ secondQuarterBranch_base k,
    reference_two_branch_phase_margin_on hδ hδ' hν hν' ρ hOpp k hk a θ hSlope hu hv hvQ⟩

theorem reference_two_branch_phase_margin
    {δ ν : ℝ} (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (k : ℕ) (hk : 321≤k) (a : ℝ) (θ : ℝ→Circle)
    (hSlope : ∀ x∈Icc a (a+2), ∀ y∈Icc a (a+2),
      dist (θ x) (θ y)≤(δ/320)*|x-y|) :
    ∃ (ρ u v : ℝ),
      ρ∈Ioo (-(1/4:ℝ)) 0 ∧ referenceAngleLift δ ν (1/4) ρ=ρ ∧ 0<cos (2*π*ρ) ∧
      u∈Ioo a (a+2) ∧ v∈Ioo a (a+2) ∧ (u:Circle)=quarter ∧
      (4*k+1) • (v:Circle)=quarter ∧
      (ν/4≤dist (θ u) (ρ:Circle) ∨ ν/2≤dist (angle δ ν (v:Circle) (θ v)) (ρ:Circle)) := by
  have hν₀ : 0<ν := (div_pos hδ (by positivity)).trans_le hν
  obtain ⟨ρ,hRho,_,hcos,hFix,hOpp⟩ := quarter_repelling_phase hδ hν₀ hν'
  obtain ⟨u,v,hu,hv,huQ,hvQ,h⟩ :=
    reference_two_branch_phase_margin_at hδ hδ' hν hν' ρ hOpp k hk a θ hSlope
  exact ⟨ρ,u,v,hRho,hFix,hcos,hu,hv,huQ,hvQ,h⟩

#print axioms secondQuarterBranch_base
#print axioms referenceAngleLift_projects
#print axioms angle_phase_distance_bound
#print axioms quarter_repelling_phase
#print axioms reference_two_branch_phase_margin_on
#print axioms reference_two_branch_phase_margin_at
#print axioms reference_two_branch_phase_margin

end
end BasinCrisis
