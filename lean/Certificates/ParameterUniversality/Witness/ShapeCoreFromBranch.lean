import Witness.PrincipalPhysicalBridge

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- The geometrical shape inputs follow from the regular
even branch, its positive anchor inequality and one specified
right repeller. In particular the left line fence does not
need to be assumed separately. -/
theorem TangencyRightBranch.shapeCore_of_repeller
    {F ψ W U w P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s q : ℝ}
    (R : TangencyRightBranch F ψ s) (C : SquarePushforwardChart F ψ W U (-s) 1)
    (H : PositiveVelocityFlow w (-s) 1 P Φ)
    (hFa : s < F s) (hQuad : deriv (deriv F) 0 < 0)
    (hq : q∈Ioo 0 1) (hFq : F q=q) (hRep : deriv F q < -1) :
    ∃ r>1, FeigenbaumShapeCoreData P F (-1) ((-1-s)/2) q r := by
  let b := (-1-s)/2
  have hLeft : (-1:ℝ) < b := by dsimp [b]; linarith only [R.scale_lt_one]
  have hB : b < 0 := by dsimp [b]; linarith only [R.scale_pos]
  have hD : Continuous (deriv F) := (contDiff_infty_iff_deriv.mp R.smoothF).2.continuous
  let S := {x : ℝ | deriv F x<0}
  have hS : IsOpen S := isOpen_lt hD continuous_const
  have h1S : (1:ℝ)∈S := R.branch_deriv 1 ⟨zero_lt_one,le_rfl⟩
  obtain ⟨η,hη,hηS⟩ := Metric.isOpen_iff.mp hS 1 h1S
  let r := 1+η/2
  have hr : 1<r := by dsimp [r]; linarith only [hη]
  have hRightD (x : ℝ) (hx : x∈Ioc 0 r) : deriv F x<0 := by
    by_cases hx1 : x≤1
    · exact R.branch_deriv _ ⟨hx.1,hx1⟩
    · have hp : 1<x := lt_of_not_ge hx1
      have hxB : x∈Metric.ball 1 η := by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hp)]
        have hx' : x≤1+η/2 := hx.2
        linarith only [hx',hη]
      exact hηS hxB
  have hMoves (x : ℝ) (hx : x∈Icc (-1) 0) : x<F x := by
    by_cases hxA : x< -s
    · exact hxA.trans_le (C.old_mapsTo (show x∈Icc (-1:ℝ) 1 from ⟨hx.1,hx.2.trans zero_le_one⟩)).1
    · have hxa : -s ≤ x := le_of_not_gt hxA
      have hNeg : -x∈Icc (0:ℝ) 1 :=
        ⟨neg_nonneg.mpr hx.2,by linarith only [hx.1]⟩
      have hsI : s∈Icc (0:ℝ) 1 := ⟨R.scale_pos.le,R.scale_lt_one.le⟩
      have hLe : (-x) ≤ s := by linarith only [hxa]
      have hFle : F s≤F (-x) := R.decreasing.antitoneOn hNeg hsI hLe
      rw [C.evenF x] at hFle
      exact hx.2.trans_lt (R.scale_pos.trans (hFa.trans_le hFle))
  have hLeftD (x : ℝ) (hx : x∈Ico (-1) 0) : 0 < deriv F x := by
    have hn : -x∈Ioc (0:ℝ) 1 := ⟨neg_pos.mpr hx.2,by linarith only [hx.1]⟩
    have hh := R.branch_deriv _ hn
    have he : deriv F (-x)= -deriv F x := even_derivative_odd C.evenF x
    rw [he] at hh
    exact neg_lt_zero.mp hh
  refine ⟨r,hr,⟨H.primitive_smooth,H.primitive_mono,H.primitive_deriv_pos,
    H.primitive_at_one,R.smoothF,hLeft,hB,hr,hMoves,hLeftD,hRightD,R.critical_value,
    deriv_zero_of_even C.evenF,hQuad,hq,hFq,hRep⟩⟩

/-- Of the branch geometry beyond the signed analytic family,
one right repeller and the principal time graph data suffice
for the same Appendix A multiplier and its seeded gap ratio. -/
theorem TangencyRightBranch.exists_appendixA_gap_of_repeller
    {F ψ W U v b P : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {s q : ℝ}
    (R : TangencyRightBranch F ψ s) (C : SquarePushforwardChart F ψ W U (-s) 1)
    (H : PositiveVelocityFlow (v-b) (-s) 1 P Φ)
    (A : AnalyticQuadraticConjugateData F v b Φ)
    (hFa : s < F s) (hQuad : deriv (deriv F) 0 < 0)
    (hq : q∈Ioo 0 1) (hFq : F q=q) (hRep : deriv F q < -1)
    (hv : ContDiff ℝ shapeSmoothOrder v) (ho : IsOddField v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : QuadraticChart E) (K : CenterGraphs Q)
    (S : PrincipalTimeInputs Q K (oddQuadraticConjugate F v Φ) 0)
    {δ A₀ : ℝ} (hδ : 1<δ) (hA₀ : 0<A₀)
    (hscale : Tendsto (fun n : ℕ => K.graph n 0/(((Real.sqrt δ)⁻¹)^n)^2) atTop (𝓝 A₀)) :
    ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1,
      let E₀ := embedding P pStar eps
      ∃ f cutoff, AppendixAShape f (E₀ 0) cutoff ∧
        let M := fun p z => p*f z
        ∃ n₀ : ℕ, ∃ B : ℕ→ℝ,
          StrictMono B ∧ (∀ n, B n < pStar) ∧
          (∀ n, minimalPeriod (M (B n)) (E₀ 0)=2^n₀*2^n) ∧
          (∀ n, firstNewAfter M (E₀ 0) (2^n₀*2^(n+1)) (B n) (B (n+1))) ∧
          Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt δ)) ∧ Real.sqrt δ≠δ := by
  obtain ⟨r,_,Core⟩ := R.shapeCore_of_repeller C H hFa hQuad hq hFq hRep
  have hL : (-1:ℝ) ≤ (-1-s)/2 := by linarith only [R.scale_lt_one]
  have hLs : (-1-s)/2 < -s := by linarith only [R.scale_lt_one]
  have hFneg : F (-1)= -s := (C.evenF 1).trans R.right_endpoint
  have hAll := exists_appendixA_with_seeded_physical_gap Core A H R.scale_pos R.scale_lt_one
    hFneg R.right_endpoint hL hLs C.old_mapsTo hv ho Q K S hδ hA₀ hscale
  refine hAll.mono (fun eps h => ?_)
  obtain ⟨pStar,hp,_,_,f,cutoff,hShape,_,hGap⟩ := h
  exact ⟨pStar,hp,f,cutoff,hShape,hGap⟩

#print axioms TangencyRightBranch.shapeCore_of_repeller
#print axioms TangencyRightBranch.exists_appendixA_gap_of_repeller

end
end FeigenbaumTangency
