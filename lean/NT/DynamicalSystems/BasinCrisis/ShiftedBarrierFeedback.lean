import NT.DynamicalSystems.BasinCrisis.BarrierSign

namespace BasinCrisis

open Set
open scoped Topology

noncomputable section

abbrev BarrierRealState := ℝ × ℝ × ℝ

/-- Moving-height coordinates keep both base coordinates. This map
does not assume that the base is independent of height. -/
def barrierShift (b : ℝ × ℝ → ℝ) (p : BarrierRealState) : BarrierRealState :=
  (p.1,p.2.1,p.2.2-b (p.1,p.2.1))

def barrierUnshift (b : ℝ × ℝ → ℝ) (p : BarrierRealState) : BarrierRealState :=
  (p.1,p.2.1,p.2.2+b (p.1,p.2.1))

/-- The coordinate change is a global homeomorphism of the real
lift. Both directions use the same moving graph. -/
def barrierShiftHomeomorph (b : ℝ × ℝ → ℝ) (hb : Continuous b) :
    BarrierRealState ≃ₜ BarrierRealState where
  toFun := barrierShift b
  invFun := barrierUnshift b
  left_inv p := by simp [barrierShift,barrierUnshift]
  right_inv p := by simp [barrierShift,barrierUnshift]
  continuous_toFun := by unfold barrierShift; fun_prop
  continuous_invFun := by unfold barrierUnshift; fun_prop

theorem barrierShift_contDiff {b : ℝ × ℝ → ℝ} {n : ℕ∞} (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (barrierShift b) := by
  unfold barrierShift
  fun_prop

theorem barrierUnshift_contDiff {b : ℝ × ℝ → ℝ} {n : ℕ∞} (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (barrierUnshift b) := by
  unfold barrierUnshift
  fun_prop

/-- Height update after actually conjugating the entire coupled map
by the moving graph. Both outgoing base coordinates are those of
the same orbit. -/
def shiftedFeedbackHeight (F : BarrierRealState → BarrierRealState) (b : ℝ × ℝ → ℝ)
    (x θ w : ℝ) : ℝ :=
  (barrierShift b (F (barrierUnshift b (x,θ,w)))).2.2

set_option maxHeartbeats 550000 in
/-- Differentiate the whole shifted height, including the feedback
of height through both outgoing base coordinates. -/
theorem shiftedFeedbackHeight_hasDerivAt
    {F : BarrierRealState → BarrierRealState} {b : ℝ × ℝ → ℝ} {x θ w : ℝ}
    {DF : BarrierRealState →L[ℝ] BarrierRealState} {Db : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt F DF (x,θ,w+b (x,θ)))
    (hb : HasFDerivAt b Db ((F (x,θ,w+b (x,θ))).1,(F (x,θ,w+b (x,θ))).2.1)) :
    let v := DF (0,0,1)
    HasDerivAt (shiftedFeedbackHeight F b x θ) (v.2.2-Db (v.1,v.2.1)) w := by
  let q (t : ℝ) : BarrierRealState := (x,θ,t+b (x,θ))
  have hq : HasDerivAt q (0,0,1) w :=
    (hasDerivAt_const w x).prodMk
      ((hasDerivAt_const w θ).prodMk ((hasDerivAt_id w).add_const (b (x,θ))))
  let D₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let D₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let D₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let v := DF (0,0,1)
  have h := hF.comp_hasDerivAt w hq
  have h₁ : HasDerivAt (fun t => (F (q t)).1) v.1 w :=
    D₁.hasFDerivAt.comp_hasDerivAt w h
  have h₂ : HasDerivAt (fun t => (F (q t)).2.1) v.2.1 w :=
    D₂.hasFDerivAt.comp_hasDerivAt w h
  have h₃ : HasDerivAt (fun t => (F (q t)).2.2) v.2.2 w :=
    D₃.hasFDerivAt.comp_hasDerivAt w h
  exact h₃.sub (hb.comp_hasDerivAt w (h₁.prodMk h₂))

/-- A positive vertical margin survives the moving coordinate
change when the product of graph slope and vertical feedback is
smaller than the margin. -/
theorem shiftedFeedbackHeight_deriv_bound
    {F : BarrierRealState → BarrierRealState} {b : ℝ × ℝ → ℝ} {x θ w Y B Q : ℝ}
    {DF : BarrierRealState →L[ℝ] BarrierRealState} {Db : ℝ × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt F DF (x,θ,w+b (x,θ)))
    (hb : HasFDerivAt b Db ((F (x,θ,w+b (x,θ))).1,(F (x,θ,w+b (x,θ))).2.1))
    (hY : Y ≤ (DF (0,0,1)).2.2) (hB : ‖Db‖ ≤ B)
    (hQ : ‖((DF (0,0,1)).1,(DF (0,0,1)).2.1)‖ ≤ Q) :
    Y-B*Q ≤ deriv (shiftedFeedbackHeight F b x θ) w := by
  let v := DF (0,0,1)
  have hN : ‖Db (v.1,v.2.1)‖ ≤ B*Q := (Db.le_opNorm _).trans
    (mul_le_mul hB hQ (norm_nonneg _) ((norm_nonneg _).trans hB))
  have hu : Db (v.1,v.2.1) ≤ B*Q := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hN)
  rw [(shiftedFeedbackHeight_hasDerivAt hF hb).deriv]
  exact sub_le_sub hY hu

/-- The exact moving band traps for the coupled map when the
quantitative vertical margin holds, with the same zero-edge
preimage as the normalized one-dimensional criterion. -/
theorem shifted_feedback_barrier_band
    (F : BarrierRealState → BarrierRealState) (b : ℝ × ℝ → ℝ) {A H c Y B Q : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hmargin : B*Q < Y)
    (hbottom : ∀ x θ, |x| ≤ A → c*x^2 ≤ shiftedFeedbackHeight F b x θ 0)
    (hzero : ∀ θ, shiftedFeedbackHeight F b 0 θ 0 = 0)
    (htop : ∀ x θ, |x| ≤ A → shiftedFeedbackHeight F b x θ H < H)
    (hder : ∀ x θ w, |x| ≤ A → w ∈ Icc 0 H →
      ∃ (DF : BarrierRealState →L[ℝ] BarrierRealState) (Db : ℝ × ℝ →L[ℝ] ℝ),
        HasFDerivAt F DF (x,θ,w+b (x,θ)) ∧
        HasFDerivAt b Db ((F (x,θ,w+b (x,θ))).1,(F (x,θ,w+b (x,θ))).2.1) ∧
        Y ≤ (DF (0,0,1)).2.2 ∧ ‖Db‖ ≤ B ∧ ‖((DF (0,0,1)).1,(DF (0,0,1)).2.1)‖ ≤ Q) :
    ∀ x θ w, |x| ≤ A → w ∈ Icc 0 H →
      shiftedFeedbackHeight F b x θ w ∈ Ico 0 H ∧ (shiftedFeedbackHeight F b x θ w=0 ↔ x=0 ∧ w=0) := by
  apply shifted_barrier_band hH hc hbottom hzero htop
  · intro x θ w hx hw
    obtain ⟨DF,Db,hF,hb,_,_,_⟩ := hder x θ w hx hw
    exact (shiftedFeedbackHeight_hasDerivAt hF hb).differentiableAt
  · intro x θ w hx hw
    obtain ⟨DF,Db,hF,hb,hY,hB,hQ⟩ := hder x θ w hx ⟨hw.1.le,hw.2.le⟩
    exact (sub_pos.mpr hmargin).trans_le (shiftedFeedbackHeight_deriv_bound hF hb hY hB hQ)

#print axioms barrierShiftHomeomorph
#print axioms shiftedFeedbackHeight_hasDerivAt
#print axioms shiftedFeedbackHeight_deriv_bound
#print axioms shifted_feedback_barrier_band

end
end BasinCrisis
