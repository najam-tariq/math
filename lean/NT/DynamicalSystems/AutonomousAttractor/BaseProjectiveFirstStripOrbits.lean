import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstStripMetric
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBackwardCocycle

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

theorem baseReturn_symm_first_iterate (p : Parameter) (z : Torus) (n : ℕ) :
    (((baseReturn p).symm^[n]) z).1=backPhaseOrbit p z.1 n := by
  induction n with
  | zero => simp [backPhaseOrbit]
  | succ n ih =>
    rw [iterate_succ_apply']
    change ((((baseReturn p).symm^[n]) z).1-(p.1:UnitAddCircle))=_
    rw [ih,backPhaseOrbit,backPhaseOrbit,succ_nsmul]
    abel

theorem baseReturn_symm_succ_fiber (p : Parameter) (θ x : UnitAddCircle) (n : ℕ) :
    (((baseReturn p).symm^[n+1]) (θ,x)).2 =
      fiberBackward p (backPhaseOrbit p θ (n+1)) (((baseReturn p).symm^[n]) (θ,x)).2 := by
  rw [iterate_succ_apply']
  change fiberBackward p ((((baseReturn p).symm^[n]) (θ,x)).1-(p.1:UnitAddCircle))
    (((baseReturn p).symm^[n]) (θ,x)).2=_
  rw [baseReturn_symm_first_iterate]
  congr 1
  rw [backPhaseOrbit,backPhaseOrbit,succ_nsmul]
  abel

theorem baseReturn_succ_fiber (p : Parameter) (θ x : UnitAddCircle) (n : ℕ) :
    (((baseReturn p)^[n+1]) (θ,x)).2 =
      fiberForward p (phaseOrbit p θ n) (((baseReturn p)^[n]) (θ,x)).2 := by
  rw [iterate_succ_apply']
  change fiberForward p (((baseReturn p)^[n]) (θ,x)).1 (((baseReturn p)^[n]) (θ,x)).2 = _
  rw [baseReturn_first_iterate]
  rfl

/-- Forward legs that avoid the critical phases stay in the checked
contracting arc and contract the chord by the product of the actual
one-step bounds. -/
theorem firstStrip_forward_orbit (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    (θ : UnitAddCircle) (n : ℕ)
    (hAvoid : ∀ k < n, phaseOrbit (α,scaleAnisotropy b hb,τ) θ k∉firstCritical b τ)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    let X := (((baseReturn p)^[n]) (θ,x)).2
    let Y := (((baseReturn p)^[n]) (θ,y)).2
    X∈firstContracting b ∧ Y∈firstContracting b ∧
      fiberChord X Y ≤ ((b⁻¹)^2)^n*fiberChord x y := by
  induction n with
  | zero => simpa using And.intro hx (And.intro hy (le_refl (fiberChord x y)))
  | succ n ih =>
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    let X := (((baseReturn p)^[n]) (θ,x)).2
    let Y := (((baseReturn p)^[n]) (θ,y)).2
    obtain ⟨hX,hY,hxy⟩ := ih (fun k hk => hAvoid k (hk.trans (Nat.lt_succ_self n)))
    dsimp only
    rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
    refine ⟨firstFiber_forward_traps b hb h₄ α τ (hAvoid n (Nat.lt_succ_self n)) hX,
      firstFiber_forward_traps b hb h₄ α τ (hAvoid n (Nat.lt_succ_self n)) hY,?_⟩
    calc
      _ ≤ (b⁻¹)^2*fiberChord X Y := firstFiber_forward_contracts_chord b hb α τ _ hX hY
      _ ≤ (b⁻¹)^2*(((b⁻¹)^2)^n*fiberChord x y) := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- A final forward step at a critical phase contracts the fiber too:
the derivative bound depends on the incoming fiber, still in C,
and not on the base phase. -/
theorem firstStrip_forward_final_chord (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    (θ : UnitAddCircle) (n : ℕ)
    (hAvoid : ∀ k < n, phaseOrbit (α,scaleAnisotropy b hb,τ) θ k∉firstCritical b τ)
    {x y : UnitAddCircle} (hx : x∈firstContracting b) (hy : y∈firstContracting b) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    fiberChord (((baseReturn p)^[n+1]) (θ,x)).2 (((baseReturn p)^[n+1]) (θ,y)).2 ≤
      ((b⁻¹)^2)^(n+1)*fiberChord x y := by
  obtain ⟨hX,hY,hxy⟩ := firstStrip_forward_orbit b hb h₄ α τ θ n hAvoid hx hy
  dsimp only
  rw [baseReturn_succ_fiber,baseReturn_succ_fiber]
  refine (firstFiber_forward_contracts_chord b hb α τ _ hX hY).trans ?_
  have h := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (b⁻¹)^2)
  refine h.trans_eq ?_
  rw [pow_succ]
  ring

/-- Backwards the inverse input phase, one shift earlier, is the phase
that must avoid the critical region. -/
theorem firstStrip_backward_orbit (b : ℝ) (hb : 0 < b) (h₄ : 4 ≤ b) (α τ : ℝ)
    (θ : UnitAddCircle) (n : ℕ)
    (hAvoid : ∀ k < n, backPhaseOrbit (α,scaleAnisotropy b hb,τ) θ (k+1)∉firstCritical b τ)
    {x y : UnitAddCircle} (hx : x∈firstExpanding b) (hy : y∈firstExpanding b) :
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    let X := (((baseReturn p).symm^[n]) (θ,x)).2
    let Y := (((baseReturn p).symm^[n]) (θ,y)).2
    X∈firstExpanding b ∧ Y∈firstExpanding b ∧
      fiberChord X Y ≤ ((2/b)^2)^n*fiberChord x y := by
  induction n with
  | zero => simpa using And.intro hx (And.intro hy (le_refl (fiberChord x y)))
  | succ n ih =>
    let p : Parameter := (α,scaleAnisotropy b hb,τ)
    let X := (((baseReturn p).symm^[n]) (θ,x)).2
    let Y := (((baseReturn p).symm^[n]) (θ,y)).2
    obtain ⟨hX,hY,hxy⟩ := ih (fun k hk => hAvoid k (hk.trans (Nat.lt_succ_self n)))
    dsimp only
    rw [baseReturn_symm_succ_fiber,baseReturn_symm_succ_fiber]
    refine ⟨firstFiber_backward_traps b hb h₄ α τ (hAvoid n (Nat.lt_succ_self n)) hX,
      firstFiber_backward_traps b hb h₄ α τ (hAvoid n (Nat.lt_succ_self n)) hY,?_⟩
    calc
      _ ≤ (2/b)^2*fiberChord X Y :=
        firstFiber_backward_contracts_chord b hb h₄ α τ (hAvoid n (Nat.lt_succ_self n)) hX hY
      _ ≤ (2/b)^2*(((2/b)^2)^n*fiberChord x y) := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by rw [pow_succ]; ring

#print axioms firstStrip_forward_orbit
#print axioms firstStrip_forward_final_chord
#print axioms firstStrip_backward_orbit

end
end AutonomousStrange.BaseProjective
