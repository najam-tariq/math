import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondHigherRegion
import NT.DynamicalSystems.AutonomousAttractor.SeparatedExcursionCount

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def forwardMark (b : ℝ) (p : Parameter) (z : Torus) (k : ℕ) : Prop :=
  phaseOrbit p z.1 k∈firstCritical b p.2.2

def backwardMark (b : ℝ) (p : Parameter) (z : Torus) (k : ℕ) : Prop :=
  backPhaseOrbit p z.1 (k+1)∈firstCritical b p.2.2

def forwardGood (b : ℝ) (p : Parameter) (z : Torus) (k : ℕ) : Prop :=
  (((baseReturn p)^[k]) z).2∈firstContracting b

def backwardGood (b : ℝ) (p : Parameter) (z : Torus) (k : ℕ) : Prop :=
  (((baseReturn p).symm^[k]) z).2∈firstExpanding b

/-- The actual discrete bad-time count up to and including n. -/
def excursionBadCount (n : ℕ) (good : ℕ→Prop) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter (fun k => ¬good k)).card

theorem forwardMark_spaced (b : ℝ) (p : Parameter) (z : Torus) {L : ℕ}
    (h : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) L)
    {i j : ℕ} (hij : i < j) (hi : forwardMark b p z i) (hj : forwardMark b p z j) :
    i+(L+1) ≤ j := by
  by_contra! H
  have h' := h (j-i) (by omega) (by omega) _ hi _ hj
  apply h'
  simp only [phaseOrbit,natCast_zsmul]
  rw [add_assoc,← add_nsmul,show i+(j-i)=j by omega]

theorem backwardMark_spaced (b : ℝ) (p : Parameter) (z : Torus) {L : ℕ}
    (h : initialNoShortReturn b p.2.2 (p.1:UnitAddCircle) L)
    {i j : ℕ} (hij : i < j) (hi : backwardMark b p z i) (hj : backwardMark b p z j) :
    i+(L+1) ≤ j := by
  by_contra! H
  have h' := h (j-i) (by omega) (by omega) _ hj _ hi
  apply h'
  simp only [backPhaseOrbit,natCast_zsmul]
  rw [show (j+1) • (p.1:UnitAddCircle)=(i+1) • (p.1:UnitAddCircle)+(j-i) • (p.1:UnitAddCircle) by
    rw [← add_nsmul,show i+1+(j-i)=j+1 by omega]]
  abel

private theorem undo_iterate_of_le (F : Torus ≃ₜ Torus) (z : Torus) {d i : ℕ} (hd : d ≤ i) :
    (F.symm^[d]) ((F^[i]) z)=(F^[i-d]) z := by
  conv_lhs => rw [show i=d+(i-d) by omega,iterate_add_apply]
  exact F.left_inv.iterate d _

/-- Control of forward excursion times on an actual iterated fiber.
Each initial critical visit can cost M+2 steps, and such visits are
separated by at least L+1. -/
theorem secondStrip_forward_excursion_control (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M L : ℕ} (hM : 0 < M) (hL : 2*M ≤ L)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) L) (z : Torus) (n : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    z.2∈firstContracting b →
    (∀ i < n, forwardMark b p z i → M-1 ≤ i) →
    (∀ i < n, phaseOrbit p z.1 i∉closure (firstHigherCritical b p M)) →
    (∀ k ≤ n, (∀ i < k, forwardMark b p z i → i+(M+2) ≤ k) → forwardGood b p z k) ∧
      excursionBadCount n (forwardGood b p z) ≤ (n/(L+1)+1)*(M+2) := by
  classical
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let G := forwardGood b p z
  let A := forwardMark b p z
  intro hz hfirst hclosed
  have hNRM : initialNoShortReturn b τ (α:UnitAddCircle) M :=
    fun k hk hkM => hNR k hk (by omega)
  have hstart : G 0 := hz
  have hsep (i j : ℕ) (hij : i < j) (_ : j < n) (hi : A i) (hj : A j) :
      i+(L+1) ≤ j := forwardMark_spaced b p z hNR hij hi hj
  have htrap (i : ℕ) (_ : i < n) (hm : ¬A i) (hg : G i) : G (i+1) := by
    change ((F^[i+1]) z).2∈firstContracting b
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_succ_fiber]
    exact firstFiber_forward_traps b hb₀ (by linarith) α τ hm hg
  have hrecover (i : ℕ) (hbound : i+(M+2) ≤ n) (hi : A i) (hg : G (i-(M-1))) :
      G (i+(M+2)) := by
    have hiN : i < n := by omega
    let w := (F^[i]) z
    have hw : w.1∈firstCritical b τ := by
      rw [show w.1=phaseOrbit p z.1 i from baseReturn_first_iterate p z i]
      exact hi
    have hw' : w.1∉closure (firstHigherCritical b p M) := by
      rw [show w.1=phaseOrbit p z.1 i from baseReturn_first_iterate p z i]
      exact hclosed i hiN
    have hiPast := hfirst i hiN hi
    have hcon := firstCritical_excursion_obstruction b α τ hb hτ hM hNRM w hw hw'
    have hC : ((F.symm^[M-1]) w).2∈firstContracting b := by
      dsimp only [w]
      rw [undo_iterate_of_le F z hiPast]
      exact hg
    have he : ((F^[i+(M+1)]) z).2∉firstExpanding b := by
      intro hE
      apply hcon
      refine ⟨hC,?_⟩
      change ((F^[M+1]) ((F^[i]) z)).2∈firstExpanding b
      rw [← iterate_add_apply,add_comm (M+1) i]
      exact hE
    have ha : ¬A (i+(M+1)) := by
      intro hj
      have hs := forwardMark_spaced b p z hNR (by omega : i < i+(M+1)) hi hj
      omega
    change ((F^[i+(M+2)]) z).2∈firstContracting b
    rw [show i+(M+2)=(i+(M+1))+1 by omega]
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_succ_fiber]
    exact interior_subset (firstScale_trapping_interior b hb₀ (by linarith) α τ _ _ ha he)
  have hD : M-1+(M+2) ≤ L+1 := by omega
  refine ⟨SeparatedExcursions.good_of_no_recent_marks (by omega) hstart hfirst
    (fun i j hij hj hi hm => (Nat.add_le_add_left hD i).trans (hsep i j hij hj hi hm))
    htrap hrecover,?_⟩
  exact SeparatedExcursions.bad_time_count (by omega) hD G A hstart hfirst hsep htrap hrecover

/-- Backward excursion control for the inverse iterates. The mark uses
the base of the forward input, one inverse step earlier in the base.
The corresponding recovery delay is M+1. -/
theorem secondStrip_backward_excursion_control (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M L : ℕ} (hM : 0 < M) (hL : 2*M ≤ L)
    (hNR : initialNoShortReturn b τ (α:UnitAddCircle) L) (z : Torus) (n : ℕ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    z.2∈firstExpanding b →
    (∀ i < n, backwardMark b p z i → M ≤ i) →
    (∀ i < n, backPhaseOrbit p z.1 (i+1)∉closure (firstHigherCritical b p M)) →
    (∀ k ≤ n, (∀ i < k, backwardMark b p z i → i+(M+1) ≤ k) → backwardGood b p z k) ∧
      excursionBadCount n (backwardGood b p z) ≤ (n/(L+1)+1)*(M+1) := by
  classical
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let G := backwardGood b p z
  let A := backwardMark b p z
  intro hz hfirst hclosed
  have hNRM : initialNoShortReturn b τ (α:UnitAddCircle) M :=
    fun k hk hkM => hNR k hk (by omega)
  have hstart : G 0 := hz
  have hsep (i j : ℕ) (hij : i < j) (_ : j < n) (hi : A i) (hj : A j) :
      i+(L+1) ≤ j := backwardMark_spaced b p z hNR hij hi hj
  have htrap (i : ℕ) (_ : i < n) (hm : ¬A i) (hg : G i) : G (i+1) := by
    change ((F.symm^[i+1]) z).2∈firstExpanding b
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_symm_succ_fiber]
    exact firstFiber_backward_traps b hb₀ (by linarith) α τ hm hg
  have hrecover (i : ℕ) (hbound : i+(M+1) ≤ n) (hi : A i) (hg : G (i-M)) :
      G (i+(M+1)) := by
    have hiN : i < n := by omega
    let w := (F.symm^[i+1]) z
    have hw : w.1∈firstCritical b τ := by
      rw [show w.1=backPhaseOrbit p z.1 (i+1) from baseReturn_symm_first_iterate p z (i+1)]
      exact hi
    have hw' : w.1∉closure (firstHigherCritical b p M) := by
      rw [show w.1=backPhaseOrbit p z.1 (i+1) from baseReturn_symm_first_iterate p z (i+1)]
      exact hclosed i hiN
    have hiPast := hfirst i hiN hi
    have hcon := firstCritical_excursion_obstruction b α τ hb hτ hM hNRM w hw hw'
    have hE : ((F^[M+1]) w).2∈firstExpanding b := by
      change ((F.symm.symm^[M+1]) ((F.symm^[i+1]) z)).2∈firstExpanding b
      rw [undo_iterate_of_le F.symm z (by omega : M+1 ≤ i+1),
        show (i+1)-(M+1)=i-M by omega]
      exact hg
    have hc : ((F.symm^[i+M]) z).2∉firstContracting b := by
      intro hC
      apply hcon
      refine ⟨?_,hE⟩
      change ((F.symm^[M-1]) ((F.symm^[i+1]) z)).2∈firstContracting b
      rw [← iterate_add_apply,show M-1+(i+1)=i+M by omega]
      exact hC
    have ha : ¬A (i+M) := by
      intro hj
      have hs := backwardMark_spaced b p z hNR (by omega : i < i+M) hi hj
      omega
    change ((F.symm^[i+(M+1)]) z).2∈firstExpanding b
    rw [show i+(M+1)=(i+M)+1 by omega]
    obtain ⟨θ,x⟩ := z
    rw [baseReturn_symm_succ_fiber]
    by_contra hn
    have hp := interior_subset (firstScale_trapping_interior b hb₀ (by linarith)
      α τ _ _ ha hn)
    change fiberForward p _ (fiberBackward p _ _)∈firstContracting b at hp
    rw [fiberForward_backward] at hp
    exact hc hp
  have hD : M+(M+1) ≤ L+1 := by omega
  refine ⟨SeparatedExcursions.good_of_no_recent_marks (by omega) hstart hfirst
    (fun i j hij hj hi hm => (Nat.add_le_add_left hD i).trans (hsep i j hij hj hi hm))
    htrap hrecover,?_⟩
  exact SeparatedExcursions.bad_time_count (by omega) hD G A hstart hfirst hsep htrap hrecover

#print axioms secondStrip_forward_excursion_control
#print axioms secondStrip_backward_excursion_control

end
end AutonomousStrange.BaseProjective
