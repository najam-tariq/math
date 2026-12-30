import NT.DynamicalSystems.BasinCrisis.MovingFrameQuotient
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFrame
import NT.DynamicalSystems.BasinCrisis.SlowProjectiveLinearization

namespace BasinCrisis

noncomputable section

/-- The shifted tangent and the two ambient normal columns. Reads of
these columns are valid pointwise and in the algebra of strip data. -/
structure MovingFrameColumns (A : Type*) where
  tangent : A × A × A
  fast : A × A × A
  slow : A × A × A

def MovingFrameColumns.delta {A : Type*} [Sub A] (Y X : MovingFrameColumns A) : MovingFrameColumns A :=
  ⟨Y.tangent-X.tangent, Y.fast-X.fast, Y.slow-X.slow⟩

def movingTripleBound {A : Type*} [Norm A] (v : A × A × A) (d : ℝ) : Prop :=
  ‖v.1‖ ≤ d ∧ ‖v.2.1‖ ≤ d ∧ ‖v.2.2‖ ≤ d

structure MovingFrameBound {A : Type*} [Norm A] (X : MovingFrameColumns A) (d : ℝ) : Prop where
  tangent : movingTripleBound X.tangent d
  fast : movingTripleBound X.fast d
  slow : movingTripleBound X.slow d

def framedNormalBlock {A : Type*} [NormedCommRing A] (k : A) (X : MovingFrameColumns A) : NormalBlock A :=
  ⟨movingNormalEntry k X.tangent.2.1 X.fast.1 X.fast.2.1,
    movingNormalEntry k X.tangent.2.1 X.slow.1 X.slow.2.1,
    movingNormalEntry k X.tangent.2.2 X.fast.1 X.fast.2.2,
    movingNormalEntry k X.tangent.2.2 X.slow.1 X.slow.2.2⟩

/-- The linear normal-block response when the tangent and ambient
columns move simultaneously. -/
def framedNormalVariation {A : Type*} [NormedCommRing A] (k : A) (X H : MovingFrameColumns A) : NormalBlock A :=
  ⟨movingNormalEntryVariation k X.tangent.2.1 X.fast.1 H.tangent.1 H.tangent.2.1 H.fast.1 H.fast.2.1,
    movingNormalEntryVariation k X.tangent.2.1 X.slow.1 H.tangent.1 H.tangent.2.1 H.slow.1 H.slow.2.1,
    movingNormalEntryVariation k X.tangent.2.2 X.fast.1 H.tangent.1 H.tangent.2.2 H.fast.1 H.fast.2.2,
    movingNormalEntryVariation k X.tangent.2.2 X.slow.1 H.tangent.1 H.tangent.2.2 H.slow.1 H.slow.2.2⟩

/-- This read is the normal block of the actual tangent-frame
conjugate, not a block taken directly from the ambient derivative. -/
theorem framedNormalBlock_actual (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec)
    (t : NewtonFrameVec) (ht : t.1 ≠ 0) :
    framedNormalBlock t.1⁻¹ ⟨t, A newtonFastUnit, A newtonSlowUnit⟩ =
      newtonNormalBlock A t ht := by
  unfold framedNormalBlock newtonNormalBlock
  dsimp only [movingNormalEntry]
  congr 1
  all_goals
    change _ = _ - (_ / t.1) * _
    rw [div_eq_mul_inv]
    ring

theorem framedNormalVariation_bound {A : Type*} [NormedCommRing A] {X H : MovingFrameColumns A} {k : A}
    {B d : ℝ} (hk : ‖k‖ ≤ 2) (ha : ‖X.tangent.2.1‖ ≤ 1) (hc : ‖X.tangent.2.2‖ ≤ 1)
    (hf : ‖X.fast.1‖ ≤ B) (hs : ‖X.slow.1‖ ≤ B) (h : MovingFrameBound H d) :
    NormalBlockBound (framedNormalVariation k X H) ((3+6*B)*d) := by
  exact ⟨movingNormalEntryVariation_bound hk ha hf h.tangent.1 h.tangent.2.1 h.fast.1 h.fast.2.1,
    movingNormalEntryVariation_bound hk ha hs h.tangent.1 h.tangent.2.1 h.slow.1 h.slow.2.1,
    movingNormalEntryVariation_bound hk hc hf h.tangent.1 h.tangent.2.2 h.fast.1 h.fast.2.2,
    movingNormalEntryVariation_bound hk hc hs h.tangent.1 h.tangent.2.2 h.slow.1 h.slow.2.2⟩

/-- Entrywise Taylor estimate for the exact moving block. The bound
also accounts for the error of the supplied ambient linear response
before reading it in the moving frame. -/
theorem framedNormalBlock_with_approximate_variation
    {A : Type*} [NormedCommRing A] {X Y H : MovingFrameColumns A} {k k' : A} {B d e : ℝ}
    (hi : k*X.tangent.1=1) (hi' : k'*Y.tangent.1=1) (hk : ‖k‖ ≤ 2) (hk' : ‖k'‖ ≤ 2)
    (ha : ‖X.tangent.2.1‖ ≤ 1) (hc : ‖X.tangent.2.2‖ ≤ 1)
    (hf : ‖X.fast.1‖ ≤ B) (hf' : ‖Y.fast.1‖ ≤ B)
    (hs : ‖X.slow.1‖ ≤ B) (hs' : ‖Y.slow.1‖ ≤ B)
    (hd : MovingFrameBound (Y.delta X) d)
    (he : MovingFrameBound ((Y.delta X).delta H) e) :
    let N := framedNormalBlock k X
    let M := framedNormalBlock k' Y
    let V := framedNormalVariation k X H
    NormalBlockBound (M.delta N) ((3+6*B)*d) ∧
    NormalBlockBound ((M.delta N).delta V) ((6+12*B)*d^2 + (3+6*B)*e) := by
  let N := framedNormalBlock k X
  let M := framedNormalBlock k' Y
  let V := framedNormalVariation k X H
  let W := framedNormalVariation k X (Y.delta X)
  have h₁ := movingNormalEntry_bounds hi hi' hk hk' ha hf hf'
    hd.tangent.1 hd.tangent.2.1 hd.fast.1 hd.fast.2.1
  have h₂ := movingNormalEntry_bounds hi hi' hk hk' ha hs hs'
    hd.tangent.1 hd.tangent.2.1 hd.slow.1 hd.slow.2.1
  have h₃ := movingNormalEntry_bounds hi hi' hk hk' hc hf hf'
    hd.tangent.1 hd.tangent.2.2 hd.fast.1 hd.fast.2.2
  have h₄ := movingNormalEntry_bounds hi hi' hk hk' hc hs hs'
    hd.tangent.1 hd.tangent.2.2 hd.slow.1 hd.slow.2.2
  have hchange : NormalBlockBound (M.delta N) ((3+6*B)*d) := ⟨h₁.1,h₂.1,h₃.1,h₄.1⟩
  have hR : NormalBlockBound ((M.delta N).delta W) ((6+12*B)*d^2) := ⟨h₁.2,h₂.2,h₃.2,h₄.2⟩
  have hdiff : W.delta V = framedNormalVariation k X ((Y.delta X).delta H) := by
    dsimp only [W, V, NormalBlock.delta, framedNormalVariation, MovingFrameColumns.delta,
      Prod.fst_sub, Prod.snd_sub]
    simp only [movingNormalEntryVariation_sub]
  have hWV : NormalBlockBound (W.delta V) ((3+6*B)*e) := by
    rw [hdiff]
    exact framedNormalVariation_bound hk ha hc hf hs he
  have hcomb (a b c : A) (h₀ : ‖a-b‖ ≤ (6+12*B)*d^2) (h₁ : ‖b-c‖ ≤ (3+6*B)*e) :
      ‖a-c‖ ≤ (6+12*B)*d^2 + (3+6*B)*e := by
    rw [show a-c = (a-b)+(b-c) by ring]
    exact (norm_add_le _ _).trans (add_le_add h₀ h₁)
  exact ⟨hchange, ⟨hcomb _ _ _ hR.lam hWV.lam, hcomb _ _ _ hR.b hWV.b,
    hcomb _ _ _ hR.c hWV.c, hcomb _ _ _ hR.a hWV.a⟩⟩

#print axioms framedNormalBlock_actual
#print axioms framedNormalVariation_bound
#print axioms framedNormalBlock_with_approximate_variation

end
end BasinCrisis
