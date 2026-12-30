import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalVelocities

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

def expandingEdge (b : ℝ) : ℝ := Real.arcsin ((b⁻¹)^3)/Real.pi

def contractingEdge (b : ℝ) : ℝ := Real.arcsin b⁻¹/Real.pi

private theorem diagonal_edge_images (b : ℝ) (hb : 0 < b) (hb₂₄ : 24 ≤ b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ+expandingEdge b < initialBandRadius b ∧
      stretch (scaleAnisotropy b hb) (contractingEdge b:UnitAddCircle) =
        ((1/2-ρ:ℝ):UnitAddCircle) ∧
      stretch (scaleAnisotropy b hb) ((1-contractingEdge b:ℝ):UnitAddCircle) =
        ((1/2+ρ:ℝ):UnitAddCircle) := by
  let c := contractingEdge b
  let e := expandingEdge b
  let a := scaleAnisotropy b hb
  have hi : 0 < b⁻¹ := inv_pos.mpr hb
  have hi₂₄ : b⁻¹ ≤ 1/24 := by
    rw [← one_div]
    exact (div_le_iff₀ hb).mpr (by nlinarith)
  have hi₁ : b⁻¹ < 1 := by linarith
  have hc₀ : 0 < c := div_pos (Real.arcsin_pos.mpr hi) Real.pi_pos
  have hc_eq : Real.pi*c=Real.arcsin b⁻¹ := by
    change Real.pi*(Real.arcsin b⁻¹/Real.pi)=_
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  have hsin : Real.sin (Real.pi*c)=b⁻¹ := by
    rw [hc_eq,Real.sin_arcsin (by linarith) hi₁.le]
  have hc₄ : c < 1/4 := by
    have hs := Real.mul_abs_le_abs_sin (x := Real.pi/4) (by
      rw [abs_of_pos (by positivity : 0 < Real.pi/4)]
      linarith [Real.pi_pos])
    have hsin₄ : (1/2:ℝ) ≤ Real.sin (Real.pi/4) := by
      have hnon := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi/4)
        (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hnon,abs_of_pos (by positivity : 0 < Real.pi/4)] at hs
      have heq : 2/Real.pi*(Real.pi/4)=(1/2:ℝ) := by field_simp [Real.pi_ne_zero] <;> norm_num
      rwa [heq] at hs
    have hlt : b⁻¹ < Real.sin (Real.pi/4) := (by linarith : b⁻¹ < 1/2).trans_le hsin₄
    have hsmall : Real.arcsin b⁻¹ < Real.pi/4 :=
      (Real.arcsin_lt_iff_lt_sin ⟨by linarith,hi₁.le⟩
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).mpr hlt
    exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hcos : 0 < Real.cos (Real.pi*c) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [mul_pos Real.pi_pos hc₀],by nlinarith [mul_lt_mul_of_pos_left hc₄ Real.pi_pos]⟩
  let t := Real.tan (Real.pi*c)
  have ht : b⁻¹ ≤ t := by
    change _ ≤ Real.tan _
    rw [Real.tan_eq_sin_div_cos,hsin]
    have ht' := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi*c)) hi.le
    exact (le_div_iff₀ hcos).mpr (by simpa only [mul_one] using ht')
  let m := b^4*t
  have hm : 0 < m := mul_pos (pow_pos hb _) (hi.trans_le ht)
  let ρ := Real.arctan m⁻¹/Real.pi
  have hρ₀ : 0 < ρ := div_pos (Real.arctan_pos.mpr (inv_pos.mpr hm)) Real.pi_pos
  have hρc : ρ < c := by
    have hs : b^2 ≤ m*t := calc
      _ = b^4*(b⁻¹)^2 := by field_simp [hb.ne']
      _ ≤ b^4*t^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hi.le (hi.trans_le ht).le).mpr ht)
        (pow_nonneg hb.le _)
      _ = _ := by dsimp [m]; ring
    have hmt : 1 < m*t := (by nlinarith : (1:ℝ) < b^2).trans_le hs
    have hinv : m⁻¹ < t := by
      rw [← one_div]
      exact (div_lt_iff₀ hm).mpr (by rwa [mul_comm])
    have he := Real.arctan_strictMono hinv
    change Real.arctan m⁻¹ < Real.arctan (Real.tan (Real.pi*c)) at he
    rw [Real.arctan_tan (by nlinarith [mul_pos Real.pi_pos hc₀])
      (by nlinarith [mul_lt_mul_of_pos_left hc₄ Real.pi_pos])] at he
    exact (div_lt_iff₀ Real.pi_pos).mpr (by rwa [mul_comm])
  have hec : e < c := div_lt_div_of_pos_right (Real.arcsin_lt_arcsin
    (by have h : (0:ℝ) ≤ (b⁻¹)^3 := by positivity
        linarith) (by
      have h := pow_lt_one₀ hi.le hi₁ (by decide : (2:ℕ)≠0)
      nlinarith only [mul_lt_mul_of_pos_left h hi]) hi₁.le) Real.pi_pos
  have hsum : 2*c < initialBandRadius b := by
    have hx : 2*c∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith,by linarith⟩
    have htest : |Real.sin (Real.pi*(2*c))| < 3/b := by
      rw [show Real.pi*(2*c)=2*(Real.pi*c) by ring,Real.sin_two_mul,hsin,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2*b⁻¹)]
      calc
        _ ≤ (2*b⁻¹)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ < _ := by rw [div_eq_mul_inv]; linarith
    simpa only [abs_of_nonneg (by positivity : 0 ≤ 2*c)] using (abs_sin_half_lt_iff hb₂₄ hx).mp htest
  have hcast (x : ℝ) : (((x-1:ℝ):UnitAddCircle)) = (x:UnitAddCircle) := by
    rw [AddCircle.coe_sub,show ((1:ℝ):UnitAddCircle)=0 by simpa using BaseSine.coe_int_circle 1,sub_zero]
  have hs : (scaleAnisotropy b hb).1^2*Real.tan (Real.pi*c)=m := by
    change (b^2)^2*Real.tan (Real.pi*c)=b^4*Real.tan (Real.pi*c)
    ring
  refine ⟨ρ,hρ₀,(by linarith : ρ+e < 2*c).trans hsum,?_ ,?_⟩
  · rw [stretch_arctan_chart _ _ hcos.ne',hs]
    change ((Real.arctan m/Real.pi:ℝ):UnitAddCircle)=_
    apply congrArg (fun z : ℝ => (z:UnitAddCircle))
    change Real.arctan m/Real.pi=1/2-Real.arctan m⁻¹/Real.pi
    rw [Real.arctan_inv_of_pos hm]
    field_simp [Real.pi_ne_zero]
    <;> ring
  · have hπ : Real.pi*(1-c)=Real.pi-Real.pi*c := by ring
    have hcos' : Real.cos (Real.pi*(1-c))≠0 := by
      rw [hπ,Real.cos_pi_sub]
      exact neg_ne_zero.mpr hcos.ne'
    rw [stretch_arctan_chart _ _ hcos',hπ,Real.tan_pi_sub,mul_neg,Real.arctan_neg,hs]
    change (((-Real.arctan m)/Real.pi:ℝ):UnitAddCircle)=_
    rw [← hcast (1/2+ρ)]
    apply congrArg (fun z : ℝ => (z:UnitAddCircle))
    change (-Real.arctan m)/Real.pi=1/2+Real.arctan m⁻¹/Real.pi-1
    rw [Real.arctan_inv_of_pos hm]
    field_simp [Real.pi_ne_zero]
    <;> ring

private theorem fiber_crossing_of_level {δ τ k : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1/16)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) (p : Parameter) (hp : p.2.2=τ)
    (x y : UnitAddCircle) (hk : k∈Ioo (initialLevel i.1 τ-δ) (initialLevel i.1 τ+δ))
    (hy : stretch p.2.1 x+(k:UnitAddCircle)+(τ:UnitAddCircle)=y) :
    ∃! θ : UnitAddCircle, θ∈initialArc δ τ i ∧ (baseReturn p (θ,x)).2=y := by
  obtain ⟨θ,⟨hθ,hθs⟩,huniq⟩ := initialArc_existsUnique_sine hδ₀ hδ₁ hτ i hk
  refine ⟨θ,⟨hθ,?_⟩,?_⟩
  · change stretch p.2.1 x+(BaseSine.sine θ:UnitAddCircle)+(p.2.2:UnitAddCircle)=y
    simpa only [hθs,hp] using hy
  · rintro φ ⟨hφ,hval⟩
    apply huniq
    refine ⟨hφ,?_⟩
    have hφs := initialArc_sine_mem hδ₀ hδ₁ hτ i hφ
    change stretch p.2.1 x+(BaseSine.sine φ:UnitAddCircle)+(p.2.2:UnitAddCircle)=y at hval
    rw [hp,← hy] at hval
    have heq := add_left_cancel (add_right_cancel hval)
    have hf₁ : BaseSine.sine φ-initialLevel i.1 τ∈Ico (-1/2:ℝ) (-1/2+1) :=
      ⟨by linarith [hφs.1],by linarith [hφs.2]⟩
    have hf₂ : k-initialLevel i.1 τ∈Ico (-1/2:ℝ) (-1/2+1) :=
      ⟨by linarith [hk.1],by linarith [hk.2]⟩
    have hf := (AddCircle.coe_eq_coe_iff_of_mem_Ico hf₁ hf₂).mp
      (by rw [AddCircle.coe_sub,AddCircle.coe_sub,heq])
    linarith

theorem initialLevel_shift (p : Bool) (τ γ : ℝ) :
    ((initialLevel p τ+γ:ℝ):UnitAddCircle)+(τ:UnitAddCircle)=
      ((1/2:ℝ):UnitAddCircle)+(γ:UnitAddCircle) := by
  have hp : ((initialLevel p τ+τ:ℝ):UnitAddCircle)=((1/2:ℝ):UnitAddCircle) := by
    unfold initialLevel
    rw [sub_add_cancel]
    cases p
    · change ((-1/2:ℝ):UnitAddCircle)=((1/2:ℝ):UnitAddCircle)
      rw [show (-1/2:ℝ)=1/2-1 by ring,AddCircle.coe_sub,
        show ((1:ℝ):UnitAddCircle)=0 by simpa using BaseSine.coe_int_circle 1,sub_zero]
    · rfl
  calc
    _ = ((initialLevel p τ+τ:ℝ):UnitAddCircle)+(γ:UnitAddCircle) := by rw [AddCircle.coe_add,AddCircle.coe_add]; abel
    _ = _ := by rw [hp]

/-- The two boundary crossings in Jäger's first critical-region
hypothesis, for the actual expanding and contracting fiber endpoints.
Each crossing occurs exactly once in each of the four critical arcs. -/
theorem firstCritical_unique_boundary_crossings (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) (i : InitialArcLabel) :
    let a := scaleAnisotropy b (by linarith)
    let δ := initialBandRadius b
    (∃! θ : UnitAddCircle, θ∈initialArc δ τ i ∧
      (baseReturn (α,a,τ) (θ,((1-contractingEdge b:ℝ):UnitAddCircle))).2 =
        ((-expandingEdge b:ℝ):UnitAddCircle)) ∧
    (∃! θ : UnitAddCircle, θ∈initialArc δ τ i ∧
      (baseReturn (α,a,τ) (θ,(contractingEdge b:UnitAddCircle))).2 =
        (expandingEdge b:UnitAddCircle)) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let a := scaleAnisotropy b hb₀
  let δ := initialBandRadius b
  let e := expandingEdge b
  let c := contractingEdge b
  obtain ⟨ρ,hρ,hγ,hL,hR⟩ := diagonal_edge_images b hb₀ hb
  let γ := ρ+e
  have he : 0 < e := div_pos (Real.arcsin_pos.mpr (by positivity)) Real.pi_pos
  have hγ₀ : 0 < γ := add_pos hρ he
  have hγ₁ : γ < δ := hγ
  have hδ := initialBandRadius_pos_le hb
  have hhalf : ((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle)=0 := by
    simpa only [two_nsmul] using BaseSine.two_mul_half
  constructor
  · refine fiber_crossing_of_level (k := initialLevel i.1 τ+(-γ)) hδ.1.le hδ.2 hτ i (α,a,τ) rfl _ _
      ⟨by linarith,by linarith⟩ ?_
    rw [add_assoc,hR,initialLevel_shift,AddCircle.coe_add,AddCircle.coe_neg,AddCircle.coe_neg]
    have hsum : ((ρ:UnitAddCircle))+ -(γ:UnitAddCircle)= -(e:UnitAddCircle) := by
      change _ = -((expandingEdge b:ℝ):UnitAddCircle)
      have h := AddCircle.coe_add (p := (1:ℝ)) ρ e
      change (γ:UnitAddCircle)=(ρ:UnitAddCircle)+(e:UnitAddCircle) at h
      rw [h]
      abel
    calc
      _ = (((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle))+((ρ:UnitAddCircle)+ -(γ:UnitAddCircle)) := by abel
      _ = _ := by rw [hhalf,zero_add,hsum]
  · refine fiber_crossing_of_level (k := initialLevel i.1 τ+γ) hδ.1.le hδ.2 hτ i (α,a,τ) rfl _ _
      ⟨by linarith,by linarith⟩ ?_
    rw [add_assoc,hL,initialLevel_shift,AddCircle.coe_sub]
    have hsum : (γ:UnitAddCircle)-(ρ:UnitAddCircle)=(e:UnitAddCircle) := by
      have h := AddCircle.coe_add (p := (1:ℝ)) ρ e
      change (γ:UnitAddCircle)=(ρ:UnitAddCircle)+(e:UnitAddCircle) at h
      rw [h]
      abel
    calc
      _ = (((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle))+((γ:UnitAddCircle)-(ρ:UnitAddCircle)) := by abel
      _ = _ := by rw [hhalf,zero_add,hsum]

#print axioms firstCritical_unique_boundary_crossings

end
end AutonomousStrange.BaseProjective
