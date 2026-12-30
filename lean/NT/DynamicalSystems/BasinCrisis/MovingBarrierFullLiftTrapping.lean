import NT.DynamicalSystems.BasinCrisis.MovingBarrierCriticalTrapping

namespace BasinCrisis

open Set Function
noncomputable section

/-- The moving height is well-defined on the horizontal circle
when the physical lift has its integer expanding deck law. -/
theorem shiftedFeedbackHeight_horizontal_periodic
    {F : BarrierRealState→BarrierRealState} {k : ℤ}
    (hDeck : ∀ p, F (p+(1,0,0))=F p+((k:ℝ),0,0))
    (l : ℝ→ℝ) (θ w : ℝ) :
    Periodic (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ w) 1 := by
  intro x
  have hP (a : ℝ) : Periodic (fun y => movingBarrierGraph l (y,a)) 1 := fun y => by
    change movingBarrierProfile (y+1)*l a=movingBarrierProfile y*l a
    rw [movingBarrierProfile_periodic y]
  have e₁ : barrierUnshift (movingBarrierGraph l) (x+1,θ,w) =
      barrierUnshift (movingBarrierGraph l) (x,θ,w)+(1,0,0) := by
    have hh : movingBarrierGraph l (x+1,θ)=movingBarrierGraph l (x,θ) := hP θ x
    change ((x+1),θ,w+movingBarrierGraph l (x+1,θ)) = _
    rw [hh]
    simp [barrierUnshift,Prod.mk_add_mk]
  unfold shiftedFeedbackHeight
  dsimp only
  rw [e₁,hDeck]
  rcases F (barrierUnshift (movingBarrierGraph l) (x,θ,w)) with ⟨u,v,h⟩
  have e₂ : movingBarrierGraph l (u+(k:ℝ),v)=movingBarrierGraph l (u,v) := by
    simpa only [Int.cast_one,mul_one] using (hP v).int_mul k u
  change h+0-movingBarrierGraph l (u+(k:ℝ),v+0)=h-movingBarrierGraph l (u,v)
  rw [add_zero,add_zero,e₂]

/-- Extend a fundamental-interval trapping proof to the full real
lift. Contact occurs at the integer lifts of the critical axis. -/
theorem shiftedFeedbackHeight_trapping_all_lifts
    {F : BarrierRealState→BarrierRealState} {k : ℤ} {H : ℝ}
    (hDeck : ∀ p, F (p+(1,0,0))=F p+((k:ℝ),0,0))
    (l : ℝ→ℝ)
    (hTrap : ∀ x θ w, |x|≤1/2 → w∈Icc 0 H →
      shiftedFeedbackHeight F (movingBarrierGraph l) x θ w∈Ico 0 H ∧
      (shiftedFeedbackHeight F (movingBarrierGraph l) x θ w=0 ↔ x=0 ∧ w=0)) :
    ∀ x θ w, w∈Icc 0 H →
      shiftedFeedbackHeight F (movingBarrierGraph l) x θ w∈Ico 0 H ∧
      (shiftedFeedbackHeight F (movingBarrierGraph l) x θ w=0 ↔
        (∃ j : ℤ, x=(j:ℝ)) ∧ w=0) := by
  intro x θ w hw
  let j := ⌊x+(1/2:ℝ)⌋
  let y := x-(j:ℝ)
  let G := fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ w
  have hy : |y|≤1/2 := by
    have e : y=Int.fract (x+(1/2:ℝ))-1/2 := by
      unfold y j Int.fract
      ring
    have h₀ := Int.fract_nonneg (x+(1/2:ℝ))
    have h₁ := Int.fract_lt_one (x+(1/2:ℝ))
    rw [e,abs_le]
    exact ⟨by linarith,by linarith⟩
  have hper := shiftedFeedbackHeight_horizontal_periodic hDeck l θ w
  have e : G x=G y := by
    have h := hper.int_mul j y
    change G (y+(j:ℝ)*1)=G y at h
    simpa only [mul_one,y,sub_add_cancel] using h
  have h := hTrap y θ w hy hw
  change G y∈Ico 0 H ∧ (G y=0 ↔ y=0 ∧ w=0) at h
  refine ⟨by change G x∈_; rw [e]; exact h.1,?_⟩
  change G x=0 ↔ _
  constructor
  · intro h₀
    rw [e] at h₀
    obtain ⟨hy₀,hw₀⟩ := h.2.mp h₀
    exact ⟨⟨j,sub_eq_zero.mp hy₀⟩,hw₀⟩
  · rintro ⟨⟨j',hj'⟩,rfl⟩
    have h00 := (hTrap 0 θ 0 (by norm_num) hw).2.mpr ⟨rfl,rfl⟩
    rw [hj']
    have hh := (shiftedFeedbackHeight_horizontal_periodic hDeck l θ 0).int_mul j' 0
    simpa only [zero_add,mul_one,h00] using hh

#print axioms shiftedFeedbackHeight_horizontal_periodic
#print axioms shiftedFeedbackHeight_trapping_all_lifts

end
end BasinCrisis
