import NT.DynamicalSystems.BasinCrisis.MovingBarrierReferenceMargins
import NT.DynamicalSystems.BasinCrisis.ExactPhysicalQuotient

namespace BasinCrisis

open Set Function Real
noncomputable section

/-- Everything outside the small postcritical fold window uses
only value comparisons with the literal zero-height-parameter
reference. The same positive margin works for every admitted map. -/
structure PostcriticalOuterMargins (L : LiftState→LiftState) (r d : ℝ) : Prop where
  inward : ∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 → (L p).2.2∈Ioo (-2:ℝ) 2
  below_inward : ∀ p : LiftState, p.2.2∈Icc (-2:ℝ) lowTop → (L p).2.2< lowTop
  low_inward : ∀ p : LiftState, p.2.2∈Icc bottom lowTop → (L p).2.2∈Ioo bottom lowTop
  upward : ∀ p : LiftState, p.2.2∈Icc (-2:ℝ) bottom → p.2.2+d≤(L p).2.2
  centre_down : ∀ θ z : ℝ, z∈Icc lowTop 2 → r≤|z| → (L (0,θ,z)).2.2≤ z-d

theorem criticalReferenceHeight_strictMono {ε η ρ : ℝ} (P : GoodParameters ε η ρ) (x : ℝ) :
    StrictMonoOn (criticalReferenceLiftHeight ε η x) (Icc (-2:ℝ) 2) := by
  have h : criticalReferenceLiftHeight ε η x=realHeight ε η 0 (x:Circle) := by
    funext z
    simp only [criticalReferenceLiftHeight,realHeight,forcing,cos1_coe_all,sub_zero]
  rw [h]
  exact P.increasing _ _

set_option maxHeartbeats 1450000 in
/-- Away from the fold, the actual zero-sheet motion is strictly
downward above the low band, and any orbit below the low band but
within the physical band steps upward. No derivative estimate of
the perturbation is needed for these margins. -/
theorem exists_postcritical_outer_margins {ε η ρ : ℝ} (P : GoodParameters ε η ρ)
    {r : ℝ} (hr : 0< r) (hr₁ : r≤ 1) :
    ∃ d : ℝ, 0< d ∧ ∀ (k : ℕ) (δ ν : ℝ) (L : LiftState→LiftState),
      (∀ p : LiftState, p.2.2∈Icc (-2:ℝ) 2 →
        ‖L p-referenceRealLift k δ ν ε η 0 p‖≤ d) →
      PostcriticalOuterMargins L r d := by
  let K : Set ℝ := Icc lowTop 2 ∩ {z | r≤|z|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have h2 : (2:ℝ)∈K := by
    refine ⟨by constructor <;> norm_num,?_⟩
    change r ≤ |(2:ℝ)|
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  have hrad := (radial_contDiff 0).continuous
  obtain ⟨w,hw,hdown⟩ := hK.exists_isMinOn ⟨2,h2⟩ hrad.continuousOn
  have hw₀ : w≠0 := by
    intro e
    have hz := hw.2
    change r≤|w| at hz
    rw [e,abs_zero] at hz
    exact hr.not_ge hz
  have hDown : 0< radial w := radial_pos
    ⟨(show (-2:ℝ)≤ lowTop by norm_num).trans hw.1.1,hw.1.2⟩
    ((show (-1:ℝ)< lowTop by norm_num).trans_le hw.1.1) hw₀
  obtain ⟨v,hv,hup⟩ := isCompact_Icc.exists_isMinOn (show (Icc (-2:ℝ) bottom).Nonempty from
    ⟨bottom,⟨by norm_num,le_rfl⟩⟩) hrad.neg.continuousOn
  have hUp : 0 < -radial v := neg_pos.mpr (radial_neg
    ⟨hv.1,hv.2.trans (by norm_num)⟩ (hv.2.trans_lt (by norm_num)))
  let A := -radial (-2)
  let B := -radial bottom
  let C := radial lowTop-2*η
  let E := radial 2-2*η
  have hA : 0< A := P.positive_window.trans P.below_physical
  have hB : 0< B := P.positive_window.trans P.below_low
  have hC : 0< C := by dsimp [C]; linarith [P.low_inward,P.positive_window]
  have hE : 0< E := by dsimp [E]; linarith [P.physical_inward,P.positive_window]
  let m := min A (min B (min C (min E (min (-radial v) (radial w)))))
  have hm : 0< m := lt_min hA (lt_min hB (lt_min hC (lt_min hE (lt_min hUp hDown))))
  have hma : m≤ A := min_le_left _ _
  have hmb : m≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m≤ C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hme : m≤ E := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmu : m≤ -radial v := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hmd : m≤ radial w := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  let d := ε*m/2
  have hd : 0< d := half_pos (mul_pos P.positive_step hm)
  refine ⟨d,hd,fun k δ ν L hNear => ?_⟩
  have herr (p : LiftState) (hp : p.2.2∈Icc (-2:ℝ) 2) :
      |(L p).2.2-criticalReferenceLiftHeight ε η p.1 p.2.2|≤ d := by
    let R := referenceRealLift k δ ν ε η 0
    have h := (norm_snd_le (L p-R p).2).trans ((norm_snd_le _).trans (hNear p hp))
    change ‖(L p).2.2-(R p).2.2‖≤ d at h
    rw [Real.norm_eq_abs,criticalReferenceLiftHeight_eq] at h
    exact h
  have hforcing (x : ℝ) : 0≤ η*(1-Real.cos ((2*Real.pi)*x)) ∧ η*(1-Real.cos ((2*Real.pi)*x))≤ 2*η := by
    have hh : 1-Real.cos ((2*Real.pi)*x)≤2 := by linarith [Real.neg_one_le_cos ((2*Real.pi)*x)]
    exact ⟨mul_nonneg P.positive_forcing.le (sub_nonneg.mpr (Real.cos_le_one _)),
      (mul_le_mul_of_nonneg_left hh P.positive_forcing.le).trans_eq (by ring)⟩
  have hBelow (p : LiftState) {a : ℝ} (hp : p.2.2∈Icc (-2:ℝ) 2) (ha : a∈Icc (-2:ℝ) 2)
      (hpa : p.2.2≤ a) (hmar : m≤ radial a-2*η) : (L p).2.2< a := by
    have he := (abs_le.mp (herr p hp)).2
    have hv := (criticalReferenceHeight_strictMono P p.1).monotoneOn hp ha hpa
    have hF := mul_le_mul_of_nonneg_left (hforcing p.1).2 P.positive_step.le
    have hh := mul_le_mul_of_nonneg_left hmar P.positive_step.le
    unfold criticalReferenceLiftHeight at hv he
    dsimp [d] at he hd
    linarith only [he,hv,hF,hh,hd]
  have hAbove (p : LiftState) {a : ℝ} (hp : p.2.2∈Icc (-2:ℝ) 2) (ha : a∈Icc (-2:ℝ) 2)
      (hpa : a≤ p.2.2) (hmar : m≤ -radial a) : a<(L p).2.2 := by
    have he := (abs_le.mp (herr p hp)).1
    have hv := (criticalReferenceHeight_strictMono P p.1).monotoneOn ha hp hpa
    have hF := mul_nonneg P.positive_step.le (hforcing p.1).1
    have hh := mul_le_mul_of_nonneg_left hmar P.positive_step.le
    unfold criticalReferenceLiftHeight at hv he
    dsimp [d] at he hd
    linarith only [he,hv,hF,hh,hd]
  have hLowTop : lowTop≤ 2 := by norm_num
  have hBottom : -2≤ bottom := by norm_num
  refine ⟨fun p hp => ⟨hAbove p hp (by constructor <;> norm_num) hp.1 hma,
      hBelow p hp (by constructor <;> norm_num) hp.2 hme⟩,?_,?_,?_,?_⟩
  · intro p hp
    exact hBelow p ⟨hp.1,hp.2.trans hLowTop⟩ (by constructor <;> norm_num) hp.2 hmc
  · intro p hp
    have hp' : p.2.2∈Icc (-2:ℝ) 2 := ⟨hBottom.trans hp.1,hp.2.trans hLowTop⟩
    exact ⟨hAbove p hp' (by constructor <;> norm_num) hp.1 hmb,
      hBelow p hp' (by constructor <;> norm_num) hp.2 hmc⟩
  · intro p hp
    have he := (abs_le.mp (herr p ⟨hp.1,hp.2.trans (by norm_num)⟩)).1
    have hF := mul_nonneg P.positive_step.le (hforcing p.1).1
    have hh := mul_le_mul_of_nonneg_left (hmu.trans (hup hp)) P.positive_step.le
    change ε*m≤ ε*(-radial p.2.2) at hh
    unfold criticalReferenceLiftHeight at he
    dsimp [d]
    dsimp [d] at he
    linarith only [he,hF,hh]
  · intro θ z hz hFar
    have he := (abs_le.mp (herr (0,θ,z) ⟨(by norm_num : (-2:ℝ)≤ lowTop).trans hz.1,hz.2⟩)).2
    have hk : z∈K := ⟨hz,hFar⟩
    have hh := mul_le_mul_of_nonneg_left (hmd.trans (hdown hk)) P.positive_step.le
    change ε*m≤ ε*radial z at hh
    change (L (0,θ,z)).2.2-criticalReferenceLiftHeight ε η 0 z≤ d at he
    rw [criticalReferenceLiftHeight] at he
    simp only [mul_zero,Real.cos_zero,sub_self] at he
    dsimp [d]
    dsimp [d] at he
    linarith only [he,hh]

#print axioms exists_postcritical_outer_margins

end
end BasinCrisis
