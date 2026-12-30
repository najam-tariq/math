import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondStripExcursions
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveGlobalChordBounds
import NT.DynamicalSystems.AutonomousAttractor.FiniteExcursionProduct

namespace AutonomousStrange.BaseProjective

open Set Function SeparatedExcursions
noncomputable section

def stripFiberWidthLE (S : Set Torus) (w : ℝ) : Prop :=
  ∀ x∈S, ∀ y∈S, x.1=y.1 → dist x.2 y.2 ≤ w

private theorem badSteps_succ_input (m : ℕ) (g : ℕ→Prop) :
    badSteps m (fun k => g (k+1)) ≤ excursionBadCount m g := by
  classical
  change (badStepIndices m (fun k => g (k+1))).card ≤ (badStepIndices (m+1) g).card
  refine Finset.card_le_card_of_injOn (fun k => k+1) ?_ ?_
  · intro k hk
    obtain ⟨hk,hg⟩ := (mem_badStepIndices m (fun k => g (k+1)) k).mp hk
    exact (mem_badStepIndices (m+1) g (k+1)).mpr ⟨by omega,hg⟩
  · intro x _ y _ h
    change x+1=y+1 at h
    omega

private theorem badSteps_forward_eq (m : ℕ) (hm : 0 < m) (g : ℕ→Prop) :
    badSteps m g = excursionBadCount (m-1) g := by
  classical
  simp only [badSteps,badStepIndices,excursionBadCount,show m-1+1=m by omega]

private theorem chord_half_to_dist (b : ℝ) (hb : 0 < b) (m : ℕ)
    (x y u v : UnitAddCircle)
    (h : fiberChord x y ≤ (b⁻¹)^(m/2)*fiberChord u v) :
    dist x y ≤ (b⁻¹)^(m/2)/2 := by
  have h' := h.trans (mul_le_mul_of_nonneg_left (fiberChord_le_two u v) (by positivity))
  exact (fiber_dist_le_chord x y).trans
    ((div_le_div_of_nonneg_right h' (by norm_num)).trans_eq (by ring))

/-- For any chosen critical region, a uniform bad-time budget for the
literal seeds gives a fiber-width bound for both actual strip images.
The backward budget concerns the recovered output of each inverse step. -/
theorem criticalStrips_exponential_fiber_width (b α τ : ℝ) (hb : 24 ≤ b)
    (J : Set UnitAddCircle) {m B : ℕ} (hm₀ : 0 < m) (hbudget : 10*(2*B) ≤ m) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    (∀ a∈criticalForwardSeed b p J m, excursionBadCount (m-1) (forwardGood b p a) ≤ B) →
    (∀ a∈criticalBackwardSeed b p J m, excursionBadCount m (backwardGood b p a) ≤ B) →
    stripFiberWidthLE (criticalForwardStrip b p J m) ((b⁻¹)^(m/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p J m) ((b⁻¹)^(m/2)/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  intro hFbudget hBbudget
  constructor
  · rintro _ ⟨⟨θ,x⟩,hx,rfl⟩ _ ⟨⟨φ,y⟩,hy,rfl⟩ he
    rw [baseReturn_first_iterate,baseReturn_first_iterate] at he
    have hθ : θ=φ := add_right_cancel he
    subst φ
    let X (k : ℕ) := (((baseReturn p)^[k]) (θ,x)).2
    let Y (k : ℕ) := (((baseReturn p)^[k]) (θ,y)).2
    let g₁ := forwardGood b p (θ,x)
    let g₂ := forwardGood b p (θ,y)
    let d (k : ℕ) := fiberChord (X k) (Y k)
    have hd₀ : 0 ≤ d 0 := fiberChord_nonneg _ _
    have hcount (a : Torus) (ha : a∈criticalForwardSeed b p J m) :
        badSteps m (forwardGood b p a) ≤ B := by
      rw [badSteps_forward_eq m hm₀]
      exact hFbudget a ha
    have hgt : 10*badSteps m (fun k => g₁ k∧g₂ k) ≤ m := by
      have hs := (badSteps_and_le m g₁ g₂).trans (Nat.add_le_add (hcount _ hx) (hcount _ hy))
      have hs' := Nat.mul_le_mul_left 10 hs
      omega
    have hglob (i : ℕ) (_ : i < m) : d (i+1) ≤ b^4*d i := by
      change fiberChord (X (i+1)) (Y (i+1)) ≤ _
      dsimp only [X,Y,d]
      rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
      exact scaledFiberForward_chord_global b α τ hb₀ hb₁ _ _ _
    have hgood (i : ℕ) (_ : i < m) (hi : g₁ i∧g₂ i) : d (i+1) ≤ b⁻¹*d i := by
      change fiberChord (X (i+1)) (Y (i+1)) ≤ _
      dsimp only [X,Y,d]
      rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
      have h := firstFiber_forward_contracts_chord b hb₀ α τ (phaseOrbit p θ i) hi.1 hi.2
      have hInv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb₁
      have hsq : (b⁻¹)^2 ≤ b⁻¹ := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hb₀.le)).trans_eq (mul_one _)
      exact h.trans (mul_le_mul_of_nonneg_right hsq (fiberChord_nonneg _ _))
    exact chord_half_to_dist b hb₀ m (X m) (Y m) x y
      (excursion_product_half_power b hb₁ m _ d hd₀ hgt hgood hglob)
  · rintro _ ⟨⟨θ,x⟩,hx,rfl⟩ _ ⟨⟨φ,y⟩,hy,rfl⟩ he
    rw [baseReturn_symm_first_iterate,baseReturn_symm_first_iterate] at he
    have hθ : θ=φ := sub_left_inj.mp he
    subst φ
    let X (k : ℕ) := (((baseReturn p).symm^[k]) (θ,x)).2
    let Y (k : ℕ) := (((baseReturn p).symm^[k]) (θ,y)).2
    let g₁ (k : ℕ) := backwardGood b p (θ,x) (k+1)
    let g₂ (k : ℕ) := backwardGood b p (θ,y) (k+1)
    let d (k : ℕ) := fiberChord (X k) (Y k)
    have hd₀ : 0 ≤ d 0 := fiberChord_nonneg _ _
    have hcount (a : Torus) (ha : a∈criticalBackwardSeed b p J m) :
        badSteps m (fun k => backwardGood b p a (k+1)) ≤ B :=
      (badSteps_succ_input m _).trans (hBbudget a ha)
    have hgt : 10*badSteps m (fun k => g₁ k∧g₂ k) ≤ m := by
      have hs := (badSteps_and_le m g₁ g₂).trans (Nat.add_le_add (hcount _ hx) (hcount _ hy))
      have hs' := Nat.mul_le_mul_left 10 hs
      omega
    have hglob (i : ℕ) (_ : i < m) : d (i+1) ≤ b^4*d i := by
      change fiberChord (X (i+1)) (Y (i+1)) ≤ _
      dsimp only [X,Y,d]
      rw [baseReturn_symm_succ_fiber,baseReturn_symm_succ_fiber]
      exact scaledFiberBackward_chord_global b α τ hb₀ hb₁ _ _ _
    have hgood (i : ℕ) (_ : i < m) (hi : g₁ i∧g₂ i) : d (i+1) ≤ b⁻¹*d i := by
      change X (i+1)∈firstExpanding b ∧ Y (i+1)∈firstExpanding b at hi
      change fiberChord (X (i+1)) (Y (i+1)) ≤ _
      dsimp only [X,Y,d] at hi ⊢
      rw [baseReturn_symm_succ_fiber,baseReturn_symm_succ_fiber] at hi ⊢
      exact scaledFiberBackward_chord_good_outputs b α τ hb₀ (by linarith) _ _ _ hi.1 hi.2
    exact chord_half_to_dist b hb₀ m (X m) (Y m) x y
      (excursion_product_half_power b hb₁ m _ d hd₀ hgt hgood hglob)

#print axioms criticalStrips_exponential_fiber_width

end
end AutonomousStrange.BaseProjective
