import Witness.LanfordUniformDepth32Suffix

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- One inverse return, expressed in the scalar trial parameter. -/
def LanfordCertifiedPhaseGraph.previousAmplitude {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (s : ℝ) : ℝ :=
  g.b (g.seedCoord s) / g.seedCoord 1

theorem LanfordCertifiedPhaseGraph.seedCoord_linear {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (s : ℝ) :
    g.seedCoord s = g.seedCoord 1*s := by
  unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
  ring

theorem LanfordCertifiedPhaseGraph.seedSlope_neg {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p) : g.seedCoord 1<0 := by
  have h := ((g.extended_seed_preparation hp hN).2 (5/12) (by norm_num)).2.1 (by norm_num)
  rw [g.seedCoord_linear] at h
  exact neg_of_mul_neg_left h.1 (by norm_num)

theorem LanfordCertifiedPhaseGraph.previousAmplitude_coord {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hk : g.seedCoord 1 ≠ 0) (s : ℝ) :
    g.seedCoord (g.previousAmplitude s)=g.b (g.seedCoord s) := by
  rw [g.seedCoord_linear,LanfordCertifiedPhaseGraph.previousAmplitude,mul_comm,div_mul_cancel₀ _ hk]

theorem LanfordCertifiedPhaseGraph.previousAmplitude_bounds {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hk : g.seedCoord 1<0) {s : ℝ}
    (hDom : |g.seedCoord s|≤lanfordPhaseRadius) (hs : 0<s) :
    0 < g.previousAmplitude s ∧
    (g.lam-1/100)*g.previousAmplitude s ≤ s ∧ s ≤ (g.lam+1/100)*g.previousAmplitude s := by
  let a := g.previousAmplitude s
  have hA : g.seedCoord a = g.b (g.seedCoord s) := g.previousAmplitude_coord hk.ne s
  have hS : g.seedCoord s<0 := by rw [g.seedCoord_linear]; exact mul_neg_of_neg_of_pos hk hs
  have hB : g.b (g.seedCoord s)<0 := by
    rcases mul_pos_iff.mp (g.inverse_sign _ hDom hS.ne) with h | h
    · exact (hS.not_ge h.1.le).elim
    · exact h.2
  have ha : 0<a := by
    rw [g.seedCoord_linear] at hA
    exact pos_of_mul_neg_right (hA.trans_lt hB) hk.le
  have h := g.inverse_residual _ hDom
  rw [←hA,g.seedCoord_linear a,g.seedCoord_linear s] at h
  rw [show g.seedCoord 1*s-g.lam*(g.seedCoord 1*a)=g.seedCoord 1*(s-g.lam*a) by ring,
    abs_mul,abs_mul,mul_left_comm ((1:ℝ)/100)] at h
  have h' : |s-g.lam*a|≤(1:ℝ)/100*a := by
    have hh := le_of_mul_le_mul_left h (abs_pos.mpr hk.ne)
    rwa [abs_of_pos ha] at hh
  refine ⟨ha,?_,?_⟩
  · linarith only [(abs_le.mp h').1]
  · linarith only [(abs_le.mp h').2]

/-- A shift of one return changes only which graph entrance is used. -/
theorem LanfordCertifiedPhaseGraph.previousAmplitude_orbit {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hk : g.seedCoord 1 ≠ 0) {s : ℝ}
    (hs : |g.seedCoord s|≤lanfordPhaseRadius) (j : ℕ) :
    g.orbit (j+1) (g.previousAmplitude s)=g.orbit j s := by
  unfold LanfordCertifiedPhaseGraph.orbit LanfordCertifiedPhaseGraph.seed
  rw [iterate_succ_apply,g.previousAmplitude_coord hk,g.inverse_return _ hs]

/-- The same multiplier time is obtained after changing both the trial
coordinate and the inverse depth. -/
theorem LanfordCertifiedPhaseGraph.previousAmplitude_time {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) (hk : g.seedCoord 1 ≠ 0) {s : ℝ}
    (hs : |g.seedCoord s|≤lanfordPhaseRadius) (c d : ℝ) (n : ℕ) :
    d*g.trialAmplitude c (g.previousAmplitude s)*((Real.sqrt g.lam)⁻¹)^n=
    d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^(n+1) := by
  have hL : 0 ≤ g.lam := by linarith only [g.lam_lower]
  unfold LanfordCertifiedPhaseGraph.trialAmplitude
  rw [g.previousAmplitude_coord hk,g.phase_scale _ hs]
  rw [show g.lam⁻¹*g.κ (g.seedCoord s)/c=g.lam⁻¹*(g.κ (g.seedCoord s)/c) by ring,
    Real.sqrt_mul (inv_nonneg.mpr hL),Real.sqrt_inv,pow_succ]
  ring

theorem LanfordCertifiedPhaseGraph.previousAmplitude_continuous {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p) {I : Set ℝ}
    (hDom : ∀ s∈I, |g.seedCoord s|≤lanfordPhaseRadius) :
    ContinuousOn g.previousAmplitude I := by
  have hLin : Continuous g.seedCoord := by
    rw [show g.seedCoord = (fun s => g.seedCoord 1*s) from funext g.seedCoord_linear]
    exact continuous_const.mul continuous_id
  exact (g.inverse_continuous.comp hLin.continuousOn (fun s hs => abs_le.mp (hDom s hs))).div_const _

/-- The gap between the next bracket's outer edge and the lower
endpoint of the bulk tiling reparametrizes inside [high,5/12].
The equality of physical times and reference orbits is exact. -/
theorem LanfordCertifiedPhaseGraph.next_bracket_seam_extended {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12) :
    g.previousAmplitude lanfordDepth32High < (8904:ℝ)/100000 ∧
    (8904:ℝ)/100000 < g.previousAmplitude (5/12) ∧
    ∀ x ∈ Icc (g.previousAmplitude lanfordDepth32High) ((8904:ℝ)/100000),
      ∃ s ∈ Icc lanfordDepth32High (5/12),
        g.previousAmplitude s=x ∧
        (∀ j : ℕ, g.orbit (j+1) x=g.orbit j s) ∧
        ∀ (c d : ℝ) (n : ℕ),
          d*g.trialAmplitude c x*((Real.sqrt g.lam)⁻¹)^n=
          d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^(n+1) := by
  have hk := g.seedSlope_neg hp hN
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) (5/12)) : |g.seedCoord s|≤lanfordPhaseRadius :=
    ((g.extended_seed_preparation hp hN).2 s hs).1
  have hOrd : lanfordDepth32High≤(5:ℝ)/12 := by norm_num [lanfordDepth32High]
  have hH₀ : 0<lanfordDepth32High := by norm_num [lanfordDepth32High]
  obtain ⟨_,hH,_⟩ := g.previousAmplitude_bounds hk (hD _ ⟨hH₀.le,hOrd⟩) hH₀
  obtain ⟨_,_,hT⟩ := g.previousAmplitude_bounds hk (s:=(5:ℝ)/12) (hD _ (by norm_num)) (by norm_num)
  have hB₁ : g.previousAmplitude lanfordDepth32High < (8904:ℝ)/100000 := by
    have hRate : 0<g.lam-1/100 := by linarith only [hLo]
    have hh : lanfordDepth32High < (g.lam-1/100)*(8904/100000) := by
      linarith only [hLo,show lanfordDepth32High=(4140380141:ℝ)/10^10 from rfl]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hH hh) hRate.le
  have hB₂ : (8904:ℝ)/100000 < g.previousAmplitude (5/12) := by
    have hRate : 0<g.lam+1/100 := by linarith only [hLo]
    have hh : (g.lam+1/100)*(8904/100000)<(5:ℝ)/12 := by linarith only [hHi]
    exact lt_of_mul_lt_mul_left (hh.trans_le hT) hRate.le
  refine ⟨hB₁,hB₂,fun x hx => ?_⟩
  have hD' (s : ℝ) (hs : s∈Icc lanfordDepth32High (5/12)) : |g.seedCoord s|≤lanfordPhaseRadius :=
    hD s ⟨hH₀.le.trans hs.1,hs.2⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hOrd (g.previousAmplitude_continuous hD')
    (show x∈Icc (g.previousAmplitude lanfordDepth32High) (g.previousAmplitude (5/12)) from
      ⟨hx.1,hx.2.trans hB₂.le⟩)
  refine ⟨s,hs,he,?_,?_⟩
  · rw [←he]
    exact g.previousAmplitude_orbit hk.ne (hD' s hs)
  · rw [←he]
    exact g.previousAmplitude_time hk.ne (hD' s hs)

/-- Restriction to the original endpoint of the bulk tiling. -/
theorem LanfordCertifiedPhaseGraph.next_bracket_seam {p : WienerCoeffs}
    (g : LanfordCertifiedPhaseGraph p)
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hN : lanfordWeightedNewton p=p)
    (hLo : (4669201609101:ℝ)/10^12≤g.lam)
    (hHi : g.lam≤(4669201609105:ℝ)/10^12) :
    g.previousAmplitude lanfordDepth32High < (89:ℝ)/1000 ∧
    (89:ℝ)/1000 < g.previousAmplitude (5/12) ∧
    ∀ x ∈ Icc (g.previousAmplitude lanfordDepth32High) ((89:ℝ)/1000),
      ∃ s ∈ Icc lanfordDepth32High (5/12),
        g.previousAmplitude s=x ∧
        (∀ j : ℕ, g.orbit (j+1) x=g.orbit j s) ∧
        ∀ (c d : ℝ) (n : ℕ),
          d*g.trialAmplitude c x*((Real.sqrt g.lam)⁻¹)^n=
          d*g.trialAmplitude c s*((Real.sqrt g.lam)⁻¹)^(n+1) := by
  have hpH : lanfordDepth32High∈Icc (0:ℝ) (5/12) := by norm_num [lanfordDepth32High]
  have hpD := ((g.extended_seed_preparation hp hN).2 _ hpH).1
  have hpP : 0<lanfordDepth32High := by norm_num [lanfordDepth32High]
  have hH := (g.previousAmplitude_bounds (g.seedSlope_neg hp hN) hpD hpP).2.1
  have hRate : 0<g.lam-1/100 := by linarith only [hLo]
  have hh : lanfordDepth32High < (g.lam-1/100)*(89/1000) := by
    linarith only [hLo,show lanfordDepth32High=(4140380141:ℝ)/10^10 from rfl]
  have hLo' : g.previousAmplitude lanfordDepth32High < (89:ℝ)/1000 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt hH hh) hRate.le
  obtain ⟨_,hh',hc⟩ := g.next_bracket_seam_extended hp hN hLo hHi
  have hCut : (89:ℝ)/1000<(8904:ℝ)/100000 := by norm_num
  exact ⟨hLo',hCut.trans hh',fun x hx => hc x ⟨hx.1,hx.2.trans hCut.le⟩⟩

#print axioms LanfordCertifiedPhaseGraph.previousAmplitude_bounds
#print axioms LanfordCertifiedPhaseGraph.previousAmplitude_orbit
#print axioms LanfordCertifiedPhaseGraph.previousAmplitude_time
#print axioms LanfordCertifiedPhaseGraph.next_bracket_seam_extended
#print axioms LanfordCertifiedPhaseGraph.next_bracket_seam

end
end FeigenbaumTangency
