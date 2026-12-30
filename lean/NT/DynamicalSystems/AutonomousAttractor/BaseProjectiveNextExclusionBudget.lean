import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcExclusion

namespace AutonomousStrange.BaseProjective

noncomputable section

def nextExclusionRadius (d η : ℝ) (T : ℕ) : ℝ :=
  min (d/16) (d*η/(8192*(T:ℝ)))

/-- Two scaled width bounds and a lower bound on the parent cell
radius suffice for both numeric exclusions. This needs no particular
choice of horizon growth or earlier return times. -/
theorem nextExclusion_scaled_budgets (b σ w d c E η : ℝ) (T : ℕ)
    (hb : 0 < b) (hσ : 0 < σ) (hc : 0 < c) (hE : 0 < E) (hη : 0 < η)
    (hT : 0 < T) (hd₀ : c/E ≤ d)
    (hD : 33/σ ≤ b) (hV : 36864/(c*η) ≤ b)
    (hWsq : w*(T:ℝ)^2 ≤ 3/b) (hWprod : (w*(T:ℝ))*E ≤ 3/b) :
    let ρ := nextExclusionRadius d η T
    0 < ρ ∧ 10*w+w ≤ σ/(T:ℝ)^2 ∧
      128*(T:ℝ)*(10*w+2*w+4*2*ρ)/(η/2) < 2*d-4*ρ := by
  dsimp only
  let ρ := nextExclusionRadius d η T
  have hd : 0 < d := (div_pos hc hE).trans_le hd₀
  have hTr : 0 < (T:ℝ) := by exact_mod_cast hT
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₁ : ρ ≤ d/16 := min_le_left _ _
  have hρ₂ : ρ ≤ d*η/(8192*(T:ℝ)) := min_le_right _ _
  have hσ' : 33/b ≤ σ := (div_le_iff₀ hb).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hD)
  have hgap : 10*w+w ≤ σ/(T:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hTr)).mpr
    calc
      _ = 11*(w*(T:ℝ)^2) := by ring
      _ ≤ 11*(3/b) := mul_le_mul_of_nonneg_left hWsq (by norm_num)
      _ = 33/b := by ring
      _ ≤ σ := hσ'
  have hV' : 9216/(b*η) ≤ c/4 := by
    have h := (div_le_iff₀ (mul_pos hc hη)).mp hV
    apply (div_le_iff₀ (mul_pos hb hη)).mpr
    rw [show (9216:ℝ)=36864/4 by norm_num,show c/4*(b*η)=b*(c*η)/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hterm0 : 3072*(T:ℝ)*w/η ≤ d/4 := by
    have h' : (3072*(T:ℝ)*w/η)*E ≤ c/4 := by
      calc
        _ = (3072/η)*((w*(T:ℝ))*E) := by ring
        _ ≤ (3072/η)*(3/b) := mul_le_mul_of_nonneg_left hWprod (by positivity)
        _ = 9216/(b*η) := by ring
        _ ≤ _ := hV'
    have hh : 3072*(T:ℝ)*w/η ≤ c/E/4 := by
      rw [show c/E/4=(c/4)/E by ring]
      exact (le_div_iff₀ hE).mpr h'
    exact hh.trans (div_le_div_of_nonneg_right hd₀ (by norm_num))
  have hterm1 : 2048*(T:ℝ)*ρ/η ≤ d/4 := by
    apply (div_le_iff₀ hη).mpr
    have h := (le_div_iff₀ (show 0 < 8192*(T:ℝ) by positivity)).mp hρ₂
    rw [show 2048*(T:ℝ)*ρ=(ρ*(8192*(T:ℝ)))/4 by ring,show d/4*η=d*η/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  refine ⟨hρ,hgap,?_⟩
  change 128*(T:ℝ)*(10*w+2*w+4*2*ρ)/(η/2) < 2*d-4*ρ
  rw [show 128*(T:ℝ)*(10*w+2*w+4*2*ρ)/(η/2)=
    3072*(T:ℝ)*w/η+2048*(T:ℝ)*ρ/η by ring]
  linarith only [hterm0,hterm1,hρ₁,hd]

#print axioms nextExclusion_scaled_budgets

end
end AutonomousStrange.BaseProjective
