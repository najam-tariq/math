import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripOrbits

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
noncomputable section

def initialNoShortReturn (b τ : ℝ) (ω : UnitAddCircle) (M : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ M → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
    y≠x+(k:ℤ) • ω

theorem positive_measure_initialNoShortReturn (σ : ℝ) (hσ : 0 < σ) (M : ℕ) (hM : 0 < M) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b≥B, ∀ ω∈BaseDiophantine.good σ,
      ∃ U : Set ℝ, IsOpen U ∧ 0 < volume U ∧ U ⊆ Ioo (1/8) (3/8) ∧
        ∀ τ∈U, initialNoShortReturn b τ ω M := by
  obtain ⟨B,hB,h⟩ := initialTwist_positive_measure_no_short_returns σ hσ M hM
  refine ⟨B,hB,?_⟩
  intro b hb ω hω
  obtain ⟨U,ho,hv,hs,hr⟩ := h b hb ω hω
  refine ⟨U,ho,hv,hs,?_⟩
  intro τ hτ k hk hkM x hx y hy he
  have hd := hr τ hτ k hk hkM x hx y hy
  rw [he,dist_self] at hd
  have hpos : 0 < b := by linarith only [hB.trans hb]
  exact hd.not_ge (by positivity)

/-- The forward seed A₀ has critical phase translated back M−1
times and fiber in the contracting arc. -/
def firstForwardSeed (b : ℝ) (p : Parameter) (M : ℕ) : Set Torus :=
  {z | phaseOrbit p z.1 (M-1)∈firstCritical b p.2.2 ∧ z.2∈firstContracting b}

/-- The backward seed B₀ has critical phase translated forward
M+1 times and fiber in the expanding arc. -/
def firstBackwardSeed (b : ℝ) (p : Parameter) (M : ℕ) : Set Torus :=
  {z | backPhaseOrbit p z.1 (M+1)∈firstCritical b p.2.2 ∧ z.2∈firstExpanding b}

def firstOverlap (b : ℝ) (p : Parameter) (M : ℕ) : Set Torus :=
  ((baseReturn p)^[M-1]) '' firstForwardSeed b p M ∩
    ((baseReturn p).symm^[M+1]) '' firstBackwardSeed b p M

/-- The first higher critical region is the interior of the actual
base projection of C₀, not a prescribed auxiliary interval. -/
def firstHigherCritical (b : ℝ) (p : Parameter) (M : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' firstOverlap b p M)

def firstForwardStrip (b : ℝ) (p : Parameter) (M : ℕ) : Set Torus :=
  ((baseReturn p)^[M]) '' firstForwardSeed b p M

def firstBackwardStrip (b : ℝ) (p : Parameter) (M : ℕ) : Set Torus :=
  ((baseReturn p).symm^[M]) '' firstBackwardSeed b p M

theorem firstStrips_inter_eq_image_overlap (b : ℝ) (p : Parameter) {M : ℕ} (hM : 0 < M) :
    firstForwardStrip b p M ∩ firstBackwardStrip b p M = (baseReturn p) '' firstOverlap b p M := by
  have h₁ : ((baseReturn p) : Torus→Torus) ∘ ((baseReturn p)^[M-1]) = ((baseReturn p)^[M]) := by
    funext z
    change baseReturn p (((baseReturn p)^[M-1]) z)=_
    conv_rhs => rw [show M=M-1+1 by omega,iterate_succ_apply']
  have h₂ : ((baseReturn p) : Torus→Torus) ∘ ((baseReturn p).symm^[M+1]) =
      ((baseReturn p).symm^[M]) := by
    funext z
    change baseReturn p (((baseReturn p).symm^[M+1]) z)=_
    rw [iterate_succ_apply',(baseReturn p).apply_symm_apply]
  unfold firstForwardStrip firstBackwardStrip firstOverlap
  rw [((baseReturn p).injective.injOn (s := (Set.univ : Set Torus))).image_inter
    (subset_univ _) (subset_univ _),Set.image_image,Set.image_image]
  change _ = (((baseReturn p : Torus→Torus) ∘ ((baseReturn p)^[M-1])) '' firstForwardSeed b p M) ∩
    (((baseReturn p : Torus→Torus) ∘ ((baseReturn p).symm^[M+1])) '' firstBackwardSeed b p M)
  rw [h₁,h₂]

theorem firstHigherCritical_subset_initial (b : ℝ) (p : Parameter) (M : ℕ) :
    firstHigherCritical b p M ⊆ firstCritical b p.2.2 := by
  intro θ hθ
  obtain ⟨z,⟨⟨u,hu,rfl⟩,_⟩,rfl⟩ := interior_subset hθ
  rw [baseReturn_first_iterate]
  exact hu.1

/-- Recover the actual seed phase for a slice of the post-collision
forward strip. This does not require slow recurrence. -/
theorem firstForwardStrip_slice (b : ℝ) (p : Parameter) {M : ℕ} (hM : 0 < M)
    (θ x : UnitAddCircle) :
    (θ+(p.1:UnitAddCircle),x)∈firstForwardStrip b p M ↔
    θ∈firstCritical b p.2.2 ∧ ∃ y∈firstContracting b,
      (((baseReturn p)^[M]) (backPhaseOrbit p θ (M-1),y)).2=x := by
  have hphase (q : UnitAddCircle) :
      phaseOrbit p q M = phaseOrbit p q (M-1)+(p.1:UnitAddCircle) := by
    unfold phaseOrbit
    have he : M-1+1=M := by omega
    conv_lhs => rw [← he,succ_nsmul]
    abel
  constructor
  · rintro ⟨⟨q,y⟩,hy,he⟩
    have hp := congrArg Prod.fst he
    rw [baseReturn_first_iterate] at hp
    change phaseOrbit p q M=θ+(p.1:UnitAddCircle) at hp
    rw [hphase] at hp
    have hq : phaseOrbit p q (M-1)=θ := add_right_cancel hp
    have hh : q=backPhaseOrbit p θ (M-1) := by
      change q + (M-1) • (p.1:UnitAddCircle)=θ at hq
      exact eq_sub_of_add_eq hq
    have hq' : phaseOrbit p (q,y).1 (M-1)=θ := hq
    exact ⟨hq' ▸ hy.1,y,hy.2,by rw [← hh]; exact congrArg Prod.snd he⟩
  · rintro ⟨hθ,y,hy,he⟩
    have hq : phaseOrbit p (backPhaseOrbit p θ (M-1)) (M-1)=θ := by
      simp [phaseOrbit,backPhaseOrbit]
    refine ⟨(backPhaseOrbit p θ (M-1),y),⟨?_ ,hy⟩,?_⟩
    · change phaseOrbit p (backPhaseOrbit p θ (M-1)) (M-1)∈firstCritical b p.2.2
      rwa [hq]
    · refine Prod.ext ?_ he
      rw [baseReturn_first_iterate]
      change phaseOrbit p (backPhaseOrbit p θ (M-1)) M=θ+(p.1:UnitAddCircle)
      rw [hphase,hq]

/-- Recover the actual seed phase for a slice of the inverse strip. -/
theorem firstBackwardStrip_slice (b : ℝ) (p : Parameter) (M : ℕ) (θ x : UnitAddCircle) :
    (θ+(p.1:UnitAddCircle),x)∈firstBackwardStrip b p M ↔
    θ∈firstCritical b p.2.2 ∧ ∃ y∈firstExpanding b,
      (((baseReturn p).symm^[M]) (phaseOrbit p θ (M+1),y)).2=x := by
  have hphase (q : UnitAddCircle) :
      backPhaseOrbit p q M = backPhaseOrbit p q (M+1)+(p.1:UnitAddCircle) := by
    rw [backPhaseOrbit,backPhaseOrbit,succ_nsmul]
    abel
  constructor
  · rintro ⟨⟨q,y⟩,hy,he⟩
    have hp := congrArg Prod.fst he
    rw [baseReturn_symm_first_iterate,hphase] at hp
    have hq : backPhaseOrbit p q (M+1)=θ := add_right_cancel hp
    have hh : q=phaseOrbit p θ (M+1) := by
      change q-(M+1) • (p.1:UnitAddCircle)=θ at hq
      exact eq_add_of_sub_eq hq
    have hq' : backPhaseOrbit p (q,y).1 (M+1)=θ := hq
    exact ⟨hq' ▸ hy.1,y,hy.2,by rw [← hh]; exact congrArg Prod.snd he⟩
  · rintro ⟨hθ,y,hy,he⟩
    have hq : backPhaseOrbit p (phaseOrbit p θ (M+1)) (M+1)=θ := by
      simp [phaseOrbit,backPhaseOrbit]
    refine ⟨(phaseOrbit p θ (M+1),y),⟨?_ ,hy⟩,?_⟩
    · change backPhaseOrbit p (phaseOrbit p θ (M+1)) (M+1)∈firstCritical b p.2.2
      rwa [hq]
    · exact Prod.ext (by rw [baseReturn_symm_first_iterate,hphase,hq]) he

theorem forwardSeed_avoids_before (b : ℝ) (p : Parameter) {M : ℕ}
    (h : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) M)
    {z : Torus} (hz : z∈firstForwardSeed b p M) {k : ℕ} (hk : k < M-1) :
    phaseOrbit p z.1 k∉firstCritical b p.2.2 := by
  intro hc
  have hd := h (M-1-k) (by omega) (by omega) _ hc _ hz.1
  apply hd
  simp only [phaseOrbit,natCast_zsmul]
  rw [add_assoc,← add_nsmul,show k+(M-1-k)=M-1 by omega]

theorem backwardSeed_avoids_inputs (b : ℝ) (p : Parameter) {M : ℕ}
    (h : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) M)
    {z : Torus} (hz : z∈firstBackwardSeed b p M) {k : ℕ} (hk : k < M) :
    backPhaseOrbit p z.1 (k+1)∉firstCritical b p.2.2 := by
  intro hc
  have hh := h (M-k) (by omega) (by omega) _ hz.1 _ hc
  apply hh
  simp only [backPhaseOrbit,natCast_zsmul]
  have hh' : (M+1) • (p.1:UnitAddCircle) = (k+1) • (p.1:UnitAddCircle)+(M-k) • (p.1:UnitAddCircle) := by
    rw [← add_nsmul,show k+1+(M-k)=M+1 by omega]
  rw [hh']
  abel

/-- Every pre-collision point lies in the contracting arc at a
critical phase, and its actual next image lies in the expanding
arc one phase later. -/
theorem firstOverlap_pre_post_bands (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ) (M : ℕ)
    (hM : 0 < M) (h : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ z∈firstOverlap b p M,
      z.1∈firstCritical b τ ∧ z.2∈firstContracting b ∧
      ((baseReturn p) z).1-(α:UnitAddCircle)∈firstCritical b τ ∧
      ((baseReturn p) z).2∈firstExpanding b := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  intro z hz
  have hZC : z.1∈firstCritical b τ ∧ z.2∈firstContracting b := by
    obtain ⟨⟨θ,x⟩,hu,rfl⟩ := hz.1
    refine ⟨?_,?_⟩
    · rw [baseReturn_first_iterate]
      exact hu.1
    · exact (firstStrip_forward_orbit b hb h₄ α τ θ (M-1)
        (fun _ hk => forwardSeed_avoids_before b p h hu hk) hu.2 hu.2).1
  refine ⟨hZC.1,hZC.2,?_ ,?_⟩
  · change z.1+(α:UnitAddCircle)-(α:UnitAddCircle)∈firstCritical b τ
    rw [add_sub_cancel_right]
    exact hZC.1
  · have him : baseReturn p z∈(baseReturn p) '' firstOverlap b p M := ⟨z,hz,rfl⟩
    rw [← firstStrips_inter_eq_image_overlap b p hM] at him
    obtain ⟨⟨θ,x⟩,hu,he⟩ := him.2
    rw [← he]
    exact (firstStrip_backward_orbit b hb h₄ α τ θ M
      (fun _ hk => backwardSeed_avoids_inputs b p h hu hk) hu.2 hu.2).1

/-- Width of a fiber slice of the actual forward strip. This is a
fiber estimate, separate from the width of the projected overlap. -/
theorem firstForwardStrip_fiber_width (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ) (M : ℕ)
    (hM : 0 < M) (h : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ z∈firstForwardStrip b p M, ∀ w∈firstForwardStrip b p M, z.1=w.1 →
      dist z.2 w.2 ≤ ((b⁻¹)^2)^M/2 := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  rintro _ ⟨⟨θ,x⟩,hX,rfl⟩ _ ⟨⟨φ,y⟩,hY,rfl⟩ he
  rw [baseReturn_first_iterate,baseReturn_first_iterate] at he
  have hθ : θ=φ := add_right_cancel he
  subst φ
  have ha : (M-1)+1=M := by omega
  have hd := firstStrip_forward_final_chord b hb h₄ α τ θ (M-1)
    (fun _ hk => forwardSeed_avoids_before b p h hX hk) hX.2 hY.2
  dsimp only at hd
  rw [ha] at hd
  refine (fiber_dist_le_chord _ _).trans ((div_le_div_of_nonneg_right hd (by norm_num)).trans ?_)
  calc
    _ ≤ (((b⁻¹)^2)^M*2)/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fiberChord_le_two _ _) (by positivity)) (by norm_num)
    _ = _ := by ring

theorem firstBackwardStrip_fiber_width (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ) (M : ℕ)
    (h : initialNoShortReturn b τ (α:UnitAddCircle) M) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    ∀ z∈firstBackwardStrip b p M, ∀ w∈firstBackwardStrip b p M, z.1=w.1 →
      dist z.2 w.2 ≤ ((2/b)^2)^M/2 := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb,τ)
  rintro _ ⟨⟨θ,x⟩,hX,rfl⟩ _ ⟨⟨φ,y⟩,hY,rfl⟩ he
  rw [baseReturn_symm_first_iterate,baseReturn_symm_first_iterate] at he
  have hθ : θ=φ := sub_left_inj.mp he
  subst φ
  obtain ⟨_,_,hd⟩ := firstStrip_backward_orbit b hb h₄ α τ θ M
    (fun _ hk => backwardSeed_avoids_inputs b p h hX hk) hX.2 hY.2
  refine (fiber_dist_le_chord _ _).trans ((div_le_div_of_nonneg_right hd (by norm_num)).trans ?_)
  calc
    _ ≤ (((2/b)^2)^M*2)/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fiberChord_le_two _ _) (by positivity)) (by norm_num)
    _ = _ := by ring

#print axioms firstStrips_inter_eq_image_overlap
#print axioms firstHigherCritical_subset_initial
#print axioms firstForwardStrip_slice
#print axioms firstBackwardStrip_slice
#print axioms firstOverlap_pre_post_bands
#print axioms firstForwardStrip_fiber_width
#print axioms firstBackwardStrip_fiber_width

end
end AutonomousStrange.BaseProjective
