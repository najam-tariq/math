import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdOrbitCertificate
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCriticalStripWidths

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The pair of seed trajectories consumes at most a tenth of the
steps from the two budgets, including the two whole recovery tails. -/
theorem thirdStrip_joint_budget (n D₀ D₁ Q₀ Q₁ : ℕ)
    (h₀ : 80*Q₀ ≤ D₀) (h₁ : 80*Q₁ ≤ D₁) (hn : 40*(Q₀+Q₁) ≤ n) :
    10*(2*((n/D₀+1)*Q₀+(n/D₁+1)*Q₁)) ≤ n := by
  have hA : 80*(n/D₀*Q₀) ≤ n := by
    rw [show 80*(n/D₀*Q₀)=n/D₀*(80*Q₀) by ring]
    exact (Nat.mul_le_mul_left _ h₀).trans (Nat.div_mul_le_self _ _)
  have hB : 80*(n/D₁*Q₁) ≤ n := by
    rw [show 80*(n/D₁*Q₁)=n/D₁*(80*Q₁) by ring]
    exact (Nat.mul_le_mul_left _ h₁).trans (Nat.div_mul_le_self _ _)
  have hE : 80*(Q₀+Q₁) ≤ 2*n := by
    rw [show 80*(Q₀+Q₁)=2*(40*(Q₀+Q₁)) by ring]
    exact Nat.mul_le_mul_left _ hn
  let B := (n/D₀+1)*Q₀+(n/D₁+1)*Q₁
  change 10*(2*B) ≤ n
  have he : 4*(20*B)=80*(n/D₀*Q₀)+80*(n/D₁*Q₁)+80*(Q₀+Q₁) := by unfold B; ring
  have hbound : 4*(20*B) ≤ 4*n := by rw [he]; omega
  omega

theorem thirdStrips_exponential_fiber_width (b α τ : ℝ) (hb : 24 ≤ b)
    {M m n L H : ℕ} (hL : 80*(M+2) ≤ L+1) (hH : 80*(m+2) ≤ H+1)
    (hn : 40*(M+m+4) ≤ n) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let J := secondHigherCritical b p M m
    ThirdOverlapOrbitControl b p M m n L H →
    stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
    stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let J := secondHigherCritical b p M m
  intro hc
  have hbgt := thirdStrip_joint_budget n (L+1) (H+1) (M+2) (m+2) hL hH
    (by omega : 40*((M+2)+(m+2)) ≤ n)
  apply criticalStrips_exponential_fiber_width b α τ hb J (by omega) hbgt
  · intro z hz
    have hd (q : ℕ) : (n-1)/(q+1)+1 ≤ n/(q+1)+1 :=
      Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    exact (hc.forward z hz).2.2.trans (add_le_add (Nat.mul_le_mul_right _ (hd L))
      (Nat.mul_le_mul_right _ (hd H)))
  · intro z hz
    exact (hc.backward z hz).2.2.trans (add_le_add
      (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))

/-- The concrete third return time is large enough for the two-band
width budget, after enlarging the base-scale threshold. -/
theorem concrete_thirdStrips_width_on_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (t : ℝ),
        let d := thirdMixedCellRadius b M L
        let V := Ioo (t-2*d) (t+2*d)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 80*firstNextReturnHorizon b M ≤ n ∧
        80*(m+2) ≤ 2*K₁*m+1 ∧ 0 < d ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := secondHigherCritical b p M m
          ThirdOverlapOrbitControl b p M m n L (2*K₁*m) ∧
          ThirdSeedSeparationData b p M m n L (2*K₁*m) (2*K₂*n) ∧
          stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) := by
  obtain ⟨A,hA,h⟩ := concrete_thirdOverlap_orbit_control_on_cell σ hσ M L K₁ K₂ hM
    (by omega) hK₁ hK₂
  let Q : ℕ := 320*K₂
  let B := max A ((Q:ℝ)^2)
  refine ⟨B,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hb₀ : 0 ≤ b := by linarith only [hA.trans hbA]
  have hQ : (Q:ℝ)^2 ≤ b := (le_max_right _ _).trans hb
  have hQ' : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀).mpr hQ)
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := by
    have hQ₀ : 0 < Q := by unfold Q; positivity
    exact hQ₀.trans_le hQ'
  let N := firstNextReturnHorizon b M
  have hQN : Q ≤ N := hQ'.trans (by
    unfold N firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  have hnscale : 80*N ≤ thirdSelfHorizon b M/(4*K₂) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K₂)).mpr
    change (80*N)*(4*K₂) ≤ N^2
    rw [show (80*N)*(4*K₂)=Q*N by unfold Q; ring,pow_two]
    exact Nat.mul_le_mul_right N hQN
  obtain ⟨hb',m,n,t,hm,htime,hmN,hmn,hnup,hn,hd,hO,hV,hsub,hctrl⟩ := h b hbA α hα
  have htime' : 40*(M+m+4) ≤ n := by
    have hh := hnscale.trans hn
    change m≤N at hmN
    omega
  have h₁ : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hH : 80*(m+2) ≤ 2*K₁*m+1 := by omega
  refine ⟨hb',m,n,t,hm,htime,hmN,hmn,hnup,hnscale.trans hn,hH,hd,hO,hV,hsub,?_⟩
  intro τ hτ
  obtain ⟨hc,hsep⟩ := hctrl τ hτ
  exact ⟨hc,hsep,thirdStrips_exponential_fiber_width b α τ hb' hspace hH htime' hc⟩

theorem concrete_thirdStrips_width (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (V : Set ℝ), M < m ∧ m < n ∧ 80*(m+2) ≤ 2*K₁*m+1 ∧
        IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let J := secondHigherCritical b p M m
          ThirdOverlapOrbitControl b p M m n L (2*K₁*m) ∧
          stripFiberWidthLE (criticalForwardStrip b p J n) ((b⁻¹)^(n/2)/2) ∧
          stripFiberWidthLE (criticalBackwardStrip b p J n) ((b⁻¹)^(n/2)/2) := by
  obtain ⟨B,hB,h⟩ := concrete_thirdStrips_width_on_cell σ hσ M L K₁ K₂ hM hspace hK₁ hK₂
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,t,hm,_,_,hmn,_,_,hH,_,hO,hV,hsub,hgeo⟩ := h b hb α hα
  exact ⟨hb',m,n,Ioo (t-2*thirdMixedCellRadius b M L) (t+2*thirdMixedCellRadius b M L),
    hm,hmn,hH,hO,hV,hsub,fun τ hτ => ⟨(hgeo τ hτ).1,(hgeo τ hτ).2.2⟩⟩

#print axioms concrete_thirdStrips_width_on_cell
#print axioms thirdStrip_joint_budget
#print axioms thirdStrips_exponential_fiber_width
#print axioms concrete_thirdStrips_width

end
end AutonomousStrange.BaseProjective
