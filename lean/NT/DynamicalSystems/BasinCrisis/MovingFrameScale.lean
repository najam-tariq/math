import NT.DynamicalSystems.BasinCrisis.MovingNormalBlock
import NT.DynamicalSystems.BasinCrisis.SlowScaleNewton

namespace BasinCrisis

noncomputable section

def holomorphicStripTriple {s : ℝ} (x : StripFunction s × StripFunction s × StripFunction s) : Prop :=
  StripHolomorphic x.1 ∧ StripHolomorphic x.2.1 ∧ StripHolomorphic x.2.2

structure HolomorphicMovingFrame {s : ℝ} (X : MovingFrameColumns (StripFunction s)) : Prop where
  tangent : holomorphicStripTriple X.tangent
  fast : holomorphicStripTriple X.fast
  slow : holomorphicStripTriple X.slow

def framedStripReciprocal {s : ℝ} (X : MovingFrameColumns (StripFunction s))
    (hx : ∀ z, (1/2 : ℝ) ≤ ‖X.tangent.1 z‖) : StripFunction s :=
  stripReciprocal X.tangent.1 (by norm_num) hx

theorem framedStripReciprocal_inverse {s : ℝ} (X : MovingFrameColumns (StripFunction s))
    (hx : ∀ z, (1/2 : ℝ) ≤ ‖X.tangent.1 z‖) :
    framedStripReciprocal X hx * X.tangent.1 = 1 := by
  ext z
  have hn : X.tangent.1 z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hx z))
  change (X.tangent.1 z)⁻¹ * X.tangent.1 z = 1
  exact inv_mul_cancel₀ hn

theorem framedStripReciprocal_bound {s : ℝ} (X : MovingFrameColumns (StripFunction s))
    (hx : ∀ z, (1/2 : ℝ) ≤ ‖X.tangent.1 z‖) : ‖framedStripReciprocal X hx‖ ≤ 2 := by
  simpa [framedStripReciprocal] using stripReciprocal_norm_le X.tangent.1 (by norm_num) hx

theorem framedNormalBlock_holomorphic {s : ℝ}
    {X : MovingFrameColumns (StripFunction s)} {k : StripFunction s}
    (hk : StripHolomorphic k) (hX : HolomorphicMovingFrame X) :
    HolomorphicStripNormal (framedNormalBlock k X) := by
  have hE {a p u : StripFunction s} (ha : StripHolomorphic a) (hp : StripHolomorphic p)
      (hu : StripHolomorphic u) : StripHolomorphic (movingNormalEntry k a p u) :=
    stripHolomorphic_sub hu (stripHolomorphic_mul (stripHolomorphic_mul hk ha) hp)
  exact ⟨hE hX.tangent.2.1 hX.fast.1 hX.fast.2.1,
    hE hX.tangent.2.1 hX.slow.1 hX.slow.2.1,
    hE hX.tangent.2.2 hX.fast.1 hX.fast.2.2,
    hE hX.tangent.2.2 hX.slow.1 hX.slow.2.2⟩

theorem framedNormalVariation_holomorphic {s : ℝ}
    {X H : MovingFrameColumns (StripFunction s)} {k : StripFunction s}
    (hk : StripHolomorphic k) (hX : HolomorphicMovingFrame X) (hH : HolomorphicMovingFrame H) :
    HolomorphicStripNormal (framedNormalVariation k X H) := by
  have hE {a p dt da dp du : StripFunction s}
      (ha : StripHolomorphic a) (hp : StripHolomorphic p) (hdt : StripHolomorphic dt)
      (hda : StripHolomorphic da) (hdp : StripHolomorphic dp) (hdu : StripHolomorphic du) :
      StripHolomorphic (movingNormalEntryVariation k a p dt da dp du) := by
    have hka := stripHolomorphic_mul hk ha
    have hδ := stripHolomorphic_mul hk (stripHolomorphic_sub hda (stripHolomorphic_mul hka hdt))
    exact stripHolomorphic_sub (stripHolomorphic_sub hdu (stripHolomorphic_mul hka hdp))
      (stripHolomorphic_mul hδ hp)
  exact ⟨hE hX.tangent.2.1 hX.fast.1 hH.tangent.1 hH.tangent.2.1 hH.fast.1 hH.fast.2.1,
    hE hX.tangent.2.1 hX.slow.1 hH.tangent.1 hH.tangent.2.1 hH.slow.1 hH.slow.2.1,
    hE hX.tangent.2.2 hX.fast.1 hH.tangent.1 hH.tangent.2.2 hH.fast.1 hH.fast.2.2,
    hE hX.tangent.2.2 hX.slow.1 hH.tangent.1 hH.tangent.2.2 hH.slow.1 hH.slow.2.2⟩

/-- Recover the actual normal block at a phase. Evaluation commutes
with its bounded-strip formulation, including the reciprocal. -/
theorem framedStripNormal_actual_at {s : ℝ} (X : MovingFrameColumns (StripFunction s))
    (hx : ∀ z, (1/2 : ℝ) ≤ ‖X.tangent.1 z‖) (z : fourierStrip s)
    (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec) (t : NewtonFrameVec) (ht : t.1 ≠ 0)
    (hT : (X.tangent.1 z, X.tangent.2.1 z, X.tangent.2.2 z) = t)
    (hF : (X.fast.1 z, X.fast.2.1 z, X.fast.2.2 z) = A newtonFastUnit)
    (hS : (X.slow.1 z, X.slow.2.1 z, X.slow.2.2 z) = A newtonSlowUnit) :
    stripNormalAt (framedNormalBlock (framedStripReciprocal X hx) X) z = newtonNormalBlock A t ht := by
  have he :
      stripNormalAt (framedNormalBlock (framedStripReciprocal X hx) X) z =
        framedNormalBlock (X.tangent.1 z)⁻¹
          ⟨(X.tangent.1 z, X.tangent.2.1 z, X.tangent.2.2 z),
            (X.fast.1 z, X.fast.2.1 z, X.fast.2.2 z),
            (X.slow.1 z, X.slow.2.1 z, X.slow.2.2 z)⟩ := rfl
  have ht₀ : X.tangent.1 z = t.1 := congrArg Prod.fst hT
  rw [he, hT, hF, hS, ht₀]
  exact framedNormalBlock_actual A t ht

/-- The scale defect after the Newton solve for the moving tangent
frame. `d` bounds the exact column increment, `e` the ambient
linearization error. The reduced normal variation is the actual
linear frame read of the proposed column corrections. -/
theorem moving_frame_scale_newton
    {s α L B d e : ℝ} {X Y H : MovingFrameColumns (StripFunction s)}
    (hL : 3 ≤ L) (hXh : HolomorphicMovingFrame X) (hYh : HolomorphicMovingFrame Y)
    (hx : ∀ z, (1/2 : ℝ) ≤ ‖X.tangent.1 z‖)
    (hy : ∀ z, (1/2 : ℝ) ≤ ‖Y.tangent.1 z‖)
    (ha : ‖X.tangent.2.1‖ ≤ 1) (hc : ‖X.tangent.2.2‖ ≤ 1)
    (hf : ‖X.fast.1‖ ≤ B) (hf' : ‖Y.fast.1‖ ≤ B)
    (hs : ‖X.slow.1‖ ≤ B) (hs' : ‖Y.slow.1‖ ≤ B)
    (hd : MovingFrameBound (Y.delta X) d)
    (he : MovingFrameBound ((Y.delta X).delta H) e)
    {P Q V : StripFunction s} (hP : ‖P‖ ≤ 1/4) (hQ : ‖Q‖ ≤ 1/4)
    (hPh : StripHolomorphic P) (h η : StripFunction s) :
    let k := framedStripReciprocal X hx
    let k' := framedStripReciprocal Y hy
    let N := framedNormalBlock k X
    let M := framedNormalBlock k' Y
    let J := framedNormalVariation k X H
    ∀ (hN : NearStripNormal s N L) (hM : NearStripNormal s M L)
      (heP : SlowGraphEquation α N P) (heQ : SlowGraphEquation α M Q),
    SlowLinearEquation α N J P V →
    let n := slowBaseN N P
    let m := slowBaseN M Q
    let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hN hP heP z).2.1
    let hm : ∀ z, ‖m z-1‖ ≤ 5/32 := fun z => (slow_graph_triangularization hL hM hQ heQ z).2.1
    let old := stripSlowLog n hn + h - stripShift α h
    let resp := stripSlowLogVariation n (slowMultiplierLinearVariation N J P V) hn
    old + (η - stripShift α η) + resp = 0 →
    ‖stripSlowLog m hm + (h+η) - stripShift α (h+η)‖ ≤
      8*((3+6*B)*d)^2 + (5/3)*((6+12*B)*d^2 + (3+6*B)*e) := by
  dsimp only
  intro hN hM heP heQ heV hsolve
  let k := framedStripReciprocal X hx
  let k' := framedStripReciprocal Y hy
  have hkh : StripHolomorphic k := stripReciprocal_holomorphic (by norm_num) hx hXh.tangent.1
  have hk'h : StripHolomorphic k' := stripReciprocal_holomorphic (by norm_num) hy hYh.tangent.1
  have hk := framedStripReciprocal_bound X hx
  have hk' := framedStripReciprocal_bound Y hy
  obtain ⟨hmove, hpred⟩ := framedNormalBlock_with_approximate_variation
    (framedStripReciprocal_inverse X hx) (framedStripReciprocal_inverse Y hy)
    hk hk' ha hc hf hf' hs hs' hd he
  have hnonneg : 0 ≤ (3+6*B)*d := (norm_nonneg _).trans hmove.a
  exact slow_scale_newton_with_predicted_block hL hN hM
    (framedNormalBlock_holomorphic hkh hXh) (framedNormalBlock_holomorphic hk'h hYh)
    hnonneg hmove hpred hP hQ hPh heP heQ heV h η hsolve

#print axioms framedNormalBlock_holomorphic
#print axioms framedNormalVariation_holomorphic
#print axioms framedStripNormal_actual_at
#print axioms moving_frame_scale_newton

end
end BasinCrisis
