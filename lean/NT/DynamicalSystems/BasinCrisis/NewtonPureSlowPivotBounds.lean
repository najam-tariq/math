import NT.DynamicalSystems.BasinCrisis.NewtonFixedLogPivot
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The reference change of the two ambient columns for the pure slow
direction. The tangent and fast column changes vanish; only the slow
output of the slow column changes. -/
def pureSlowReferenceColumns {s : ℝ} (ε : ℝ) : MovingFrameColumns (StripFunction s) :=
  ⟨(0,0,0),(0,0,0),(0,0,(-(2*(ε:ℂ))) • 1)⟩

theorem framedNormalVariation_delta {A : Type*} [NormedCommRing A]
    (k : A) (X H J : MovingFrameColumns A) :
    (framedNormalVariation k X H).delta (framedNormalVariation k X J) =
      framedNormalVariation k X (H.delta J) := by
  simp only [NormalBlock.delta,framedNormalVariation,MovingFrameColumns.delta,
    Prod.fst_sub,Prod.snd_sub,movingNormalEntryVariation_sub]

/-- Predicting the pure slow columns close to their reference values
gives the corresponding normal block comparison without requiring
the old frame itself to equal its reference. -/
theorem pureSlow_predicted_block_close {s B ε d : ℝ}
    (k : StripFunction s) (X H : MovingFrameColumns (StripFunction s))
    (hk : ‖k‖ ≤ 2) (ht₁ : ‖X.tangent.2.1‖ ≤ 1) (ht₂ : ‖X.tangent.2.2‖ ≤ 1)
    (hf : ‖X.fast.1‖ ≤ B) (hg : ‖X.slow.1‖ ≤ B)
    (h : MovingFrameBound (H.delta (pureSlowReferenceColumns ε)) d) :
    let J := framedNormalVariation k X H
    ‖J.lam‖ ≤ (3+6*B)*d ∧ ‖J.b‖ ≤ (3+6*B)*d ∧ ‖J.c‖ ≤ (3+6*B)*d ∧
      ‖J.a + (2*(ε:ℂ)) • (1:StripFunction s)‖ ≤ (3+6*B)*d := by
  let R := (-(2*(ε:ℂ))) • (1:StripFunction s)
  have hRef : framedNormalVariation k X (pureSlowReferenceColumns ε) = ⟨0,0,0,R⟩ := by
    simp [framedNormalVariation,pureSlowReferenceColumns,movingNormalEntryVariation,frameRatioVariation,R]
  have hdiff := framedNormalVariation_bound hk ht₁ ht₂ hf hg h
  rw [← framedNormalVariation_delta,hRef] at hdiff
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [NormalBlock.delta,sub_zero] using hdiff.lam
  · simpa only [NormalBlock.delta,sub_zero] using hdiff.b
  · simpa only [NormalBlock.delta,sub_zero] using hdiff.c
  · simpa only [NormalBlock.delta,R,neg_smul,sub_neg_eq_add] using hdiff.a

/-- A reference-error estimate that keeps the *actual* bound on the
coupling coefficient. Thus it vanishes at the reference even though
the direct slow derivative there is nonzero. -/
theorem actual_log_pure_slow_small {s α ε η e : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (he : 0 ≤ e)
    (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s)
    (hl : ‖H.1.val‖ ≤ e) (hb : ‖H.2.1.val‖ ≤ e) (hc : ‖H.2.2.1.val‖ ≤ e)
    (ha : ‖H.2.2.2.val + (2*(ε:ℂ)) • (1:StripFunction s)‖ ≤ e)
    (hn : ‖F.nSlow.val-1‖ ≤ η) (hslow : ‖F.N.c.val‖ ≤ η) :
    ‖(F.logBlockResponse H + (2*(ε:ℂ)) • (1:NewtonAnalytic s)).val‖ ≤
      (32/27)*(e+(1/4)*e+η*((5/4)*(2*ε+e))+η*(2*ε)) := by
  let r := (-(2*(ε:ℂ))) • (1:StripFunction s)
  let n := F.nSlow.val
  let inv := F.invSlow.val
  let v := (F.slopeResponse H).val
  have hr : ‖r‖ ≤ 2*ε := by
    have he' : ‖(2*(ε:ℂ))‖ = 2*ε := by rw [norm_mul]; simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_neg,he']
    exact (mul_le_mul_of_nonneg_left (newtonBudget_one (s:=s)) (by positivity)).trans_eq (mul_one _)
  have ha' : ‖H.2.2.2.val-r‖ ≤ e := by
    simpa only [r,neg_smul,sub_neg_eq_add] using ha
  have hAnorm : ‖H.2.2.2.val‖ ≤ 2*ε+e := by
    have heq : H.2.2.2.val = r+(H.2.2.2.val-r) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hr ha')
  have hInc : NormalBlockBound (newtonIncrementBlock H) (2*ε+e) :=
    ⟨hl.trans (by linarith),hb.trans (by linarith),hc.trans (by linarith),hAnorm⟩
  have hv : ‖v‖ ≤ (5/4)*(2*ε+e) := F.slopeResponse_bound H hInc
  have hi : ‖inv‖ ≤ (32/27:ℝ) := by
    simpa [inv,NewtonSlowOperatorFrame.invSlow] using newtonAnalyticReciprocal_bound F.nSlow (by norm_num)
      (fun z => slow_multiplier_lower (F.slowNear z))
  have hmul {x y : StripFunction s} {A B : ℝ} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
    ‖x*y‖ ≤ A*B := (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hProd : inv*n = 1 := by
    ext z
    change (n z)⁻¹ * n z = 1
    exact inv_mul_cancel₀ (slow_multiplier_nonzero (F.slowNear z))
  let g := H.2.2.2.val+F.P.val*H.2.2.1.val+F.N.c.val*v
  have hsplit : g-n*r = (H.2.2.2.val-r)+F.P.val*H.2.2.1.val+F.N.c.val*v-(n-1)*r := by
    dsimp only [g]
    ring
  have hB : ‖g-n*r‖ ≤ e+(1/4)*e+η*((5/4)*(2*ε+e))+η*(2*ε) := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha' (hmul F.small hc))) (hmul hslow hv))) (hmul hn hr))
  change ‖inv*g + (2*(ε:ℂ)) • (1:StripFunction s)‖ ≤ _
  have heq : inv*g+(2*(ε:ℂ)) • (1:StripFunction s) = inv*(g-n*r) := by
    rw [mul_sub,← mul_assoc,hProd,one_mul]
    unfold r
    rw [neg_smul,sub_neg_eq_add]
  rw [heq]
  exact hmul hi hB

/-- Third pivot at a fixed interior width with a concrete pure slow
column comparison and a nearby free response. The last clause gives
the very same mean at every compatible restriction of the data. -/
theorem fixed_actual_log_pivot_from_columns {V H s α ε B d η C D : ℝ}
    (hs : 0 < s) (h : s ≤ H) (hε : 0 < ε) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (F : NewtonSlowOperatorFrame H α)
    (A : NewtonDirections (NewtonAnalytic V) →ₗ[ℂ] NewtonBlockIncrement H)
    (p : NewtonDirections (NewtonAnalytic V)) (hp : newtonDirectionSize (p-newtonPureSlow V) ≤ D)
    (hA : ∀ q, NormalBlockBound (newtonIncrementBlock (A q)) (C*newtonDirectionSize q))
    (k : StripFunction H) (X Z : MovingFrameColumns (StripFunction H))
    (hk : ‖k‖ ≤ 2) (ht₁ : ‖X.tangent.2.1‖ ≤ 1) (ht₂ : ‖X.tangent.2.2‖ ≤ 1)
    (hf : ‖X.fast.1‖ ≤ B) (hg : ‖X.slow.1‖ ≤ B)
    (hColumns : MovingFrameBound (Z.delta (pureSlowReferenceColumns ε)) d)
    (hActual : newtonIncrementBlock (A (newtonPureSlow V)) = framedNormalVariation k X Z)
    (hn : ‖F.nSlow.val-1‖ ≤ η) (hslow : ‖F.N.c.val‖ ≤ η)
    (hSmall : let e := (3+6*B)*d
      (32/27)*(e+(1/4)*e+η*((5/4)*(2*ε+e))+η*(2*ε))+((5/3)*C)*D ≤ ε) :
    ε ≤ ‖newtonMean hs
      ((F.restrict h).logBlockResponse (newtonBlockIncrementRestrict h (A p)))‖ := by
  let H₀ := A (newtonPureSlow V)
  let e := (3+6*B)*d
  obtain ⟨hl,hb,hc,ha⟩ := pureSlow_predicted_block_close k X Z hk ht₁ ht₂ hf hg hColumns
  rw [← hActual] at hl hb hc ha
  have hPure := actual_log_pure_slow_small hε hη (show 0 ≤ e by dsimp [e]; positivity) F H₀ hl hb hc ha hn hslow
  exact fixed_actual_log_pivot hs h hε hC F A p hp hA hPure hSmall

#print axioms pureSlow_predicted_block_close
#print axioms actual_log_pure_slow_small
#print axioms fixed_actual_log_pivot_from_columns

end
end CoupledNewtonData
end BasinCrisis
