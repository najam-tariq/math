import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleAmbientErrors

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem MovingFrameBound.from_delta {A : Type*} [NormedAddCommGroup A]
    {X Y : MovingFrameColumns A} {b d : ℝ}
    (hX : MovingFrameBound X b) (hY : MovingFrameBound (Y.delta X) d) :
    MovingFrameBound Y (b+d) := by
  have m {x y : A} (hx : ‖x‖ ≤ b) (hxy : ‖y-x‖ ≤ d) : ‖y‖ ≤ b+d := by
    rw [show y=x+(y-x) by abel]
    exact (norm_add_le _ _).trans (add_le_add hx hxy)
  exact ⟨⟨m hX.tangent.1 hY.tangent.1,m hX.tangent.2.1 hY.tangent.2.1,m hX.tangent.2.2 hY.tangent.2.2⟩,
    ⟨m hX.fast.1 hY.fast.1,m hX.fast.2.1 hY.fast.2.1,m hX.fast.2.2 hY.fast.2.2⟩,
    ⟨m hX.slow.1 hY.slow.1,m hX.slow.2.1 hY.slow.2.1,m hX.slow.2.2 hY.slow.2.2⟩⟩

theorem MovingFrameBound.paired_from_delta {A : Type*} [NormedAddCommGroup A]
    {X Y X' Y' : MovingFrameColumns A} {b d : ℝ}
    (hX : MovingFrameBound (X.delta X') b)
    (hY : MovingFrameBound ((Y.delta X).delta (Y'.delta X')) d) :
    MovingFrameBound (Y.delta Y') (b+d) := by
  have h : ((Y.delta Y').delta (X.delta X')) = ((Y.delta X).delta (Y'.delta X')) := by
    cases X; cases Y; cases X'; cases Y'
    unfold MovingFrameColumns.delta
    congr 1 <;> apply Prod.ext <;> first | (simp only [Prod.fst_sub]; abel) |
      (apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> abel)
  exact MovingFrameBound.from_delta hX (h.symm ▸ hY)

/-- Smallness permits looser linear bounds on the actual column
changes while retaining the sharper quadratic Taylor error. -/
theorem scale_actual_column_budgets {s α β K e d g : ℝ}
    (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    (hK : 2 ≤ K) (he : 0 ≤ e) (he₁ : e ≤ 1) (hd : 0 ≤ d) (hg : 0 ≤ g) (hed : e*d ≤ g)
    (hs : K^51*e ≤ 1)
    (hX : MovingFrameBound W.X K) (hX' : MovingFrameBound Z.X K)
    (hB : MovingFrameBound (W.X.delta Z.X) (K^12*d))
    (hP : MovingFrameBound W.H (K^50*e)) (hP' : MovingFrameBound Z.H (K^50*e))
    (hΔ : MovingFrameBound (W.H.delta Z.H) (K^136*g))
    (hA : MovingFrameBound W.ambientColumnError (K*(K^49*e)^2))
    (hA' : MovingFrameBound Z.ambientColumnError (K*(K^49*e)^2))
    (hΔA : MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError)
      (K*(K^49*e)*(K^134*g)+K*(K^49*e)^2*d)) :
    MovingFrameBound (W.Y.delta W.X) (K^51*e) ∧
      MovingFrameBound (Z.Y.delta Z.X) (K^51*e) ∧
      MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) (K^137*g) ∧
      MovingFrameBound (W.Y.delta Z.Y) (K^137*(d+g)) ∧
      MovingFrameBound W.Y (2*K) ∧ MovingFrameBound Z.Y (2*K) ∧
      MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) (K^185*(e*g)) := by
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hM : 0 ≤ K^49*e := mul_nonneg (pow_nonneg hK₀ 49) he
  have hM₁ : K^49*e ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) he).trans hs
  have h50 : 0 ≤ K^50*e := mul_nonneg (pow_nonneg hK₀ 50) he
  have hAbs : K^50*e+K*(K^49*e)^2 ≤ K^51*e := by
    have hA₂ : K*(K^49*e)^2 ≤ K^50*e := by
      rw [show K*(K^49*e)^2=(K^50*e)*(K^49*e) by ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hM₁ h50
    calc
      _ ≤ 2*(K^50*e) := by linarith
      _ ≤ K*(K^50*e) := mul_le_mul_of_nonneg_right hK h50
      _ = _ := by ring
  have hErrLin : K*(K^49*e)*(K^134*g)+K*(K^49*e)^2*d ≤ K^136*g := by
    have a₁ : K*(K^49*e)*(K^134*g) ≤ K^135*g := by
      rw [show K*(K^49*e)*(K^134*g)=(K^135*g)*(K^49*e) by ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hM₁ (mul_nonneg (pow_nonneg hK₀ 135) hg)
    have a₂ : K*(K^49*e)^2*d ≤ K^135*g := by
      calc
        _ = (K^50*(e*d))*(K^49*e) := by ring
        _ ≤ K^50*(e*d) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hM₁
            (mul_nonneg (pow_nonneg hK₀ 50) (mul_nonneg he hd))
        _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK₁ (by decide)) hed (mul_nonneg he hd) (pow_nonneg hK₀ _)
    calc
      _ ≤ 2*(K^135*g) := by linarith
      _ ≤ K*(K^135*g) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 135) hg)
      _ = _ := by ring
  have hErrQuad : K*(K^49*e)*(K^134*g)+K*(K^49*e)^2*d ≤ K^185*(e*g) := by
    have h₁ : K*(K^49*e)*(K^134*g) ≤ K^184*(e*g) := le_of_eq (by ring)
    have h₂ : K*(K^49*e)^2*d ≤ K^184*(e*g) := by
      rw [show K*(K^49*e)^2*d=K^99*(e*(e*d)) by ring]
      exact mul_le_mul (pow_le_pow_right₀ hK₁ (by decide)) (mul_le_mul_of_nonneg_left hed he)
        (by positivity) (pow_nonneg hK₀ _)
    calc
      _ ≤ 2*(K^184*(e*g)) := by linarith
      _ ≤ K*(K^184*(e*g)) := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_nonneg hK₀ 184) (mul_nonneg he hg))
      _ = _ := by ring
  have hΔW : MovingFrameBound (W.Y.delta W.X) (K^51*e) :=
    movingFrameBound_mono (MovingFrameBound.from_delta hP hA) hAbs
  have hΔZ : MovingFrameBound (Z.Y.delta Z.X) (K^51*e) :=
    movingFrameBound_mono (MovingFrameBound.from_delta hP' hA') hAbs
  have hNew : MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) (K^137*g) := by
    apply movingFrameBound_mono (actual_frame_increment_mixed_of_prediction W Z hΔ hΔA)
    have h := mul_nonneg (pow_nonneg hK₀ 136) hg
    calc
      _ ≤ 2*(K^136*g) := by linarith
      _ ≤ K*(K^136*g) := mul_le_mul_of_nonneg_right hK h
      _ = _ := by ring
  have hNew' : MovingFrameBound (W.Y.delta Z.Y) (K^137*(d+g)) := by
    apply movingFrameBound_mono (MovingFrameBound.paired_from_delta hB hNew)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hd) le_rfl
  exact ⟨hΔW,hΔZ,hNew,hNew',
    movingFrameBound_mono (MovingFrameBound.from_delta hX hΔW) (by linarith),
    movingFrameBound_mono (MovingFrameBound.from_delta hX' hΔZ) (by linarith),movingFrameBound_mono hΔA hErrQuad⟩

#print axioms scale_actual_column_budgets

end
end CoupledNewtonData
end BasinCrisis
