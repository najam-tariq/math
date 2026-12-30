import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthScaleStart
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformScaleTransition

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Run the uniform exclusion once from the actual fifth family.
The retained sixth self-separated children meet the first dyadic
allowance and already have the radius required for stage one. -/
theorem concrete_sixth_relative_self_partition (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let A := fourthSelfHorizon b M
        let T := squareHorizon A 2
        let d := fifthMixedCellRadius b M m n L
        let c := sixthStartConstant L
        let U := Ioo (v-2*d) (v+2*d)
        let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        ∃ (C : ℕ) (keep : Fin C→Bool) (left right : Fin C→ℝ),
          0 < C ∧
          (∀ j, Ioo (left j) (right j)⊆U ∧
            c*(b⁻¹)^(2*squareHorizon A 1) ≤ (right j-left j)/4) ∧
          Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
          (let retained := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
           0 < volume retained ∧ volume (U \ retained)≤(4:ℝ≥0∞)⁻¹*volume U) ∧
          ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
            FifthOverlapOrbitControl b (p τ) M m n q r L (2*512*m) (2*512*n) (2*512*q) ∧
            ∀ k : ℕ, 0 < k → k ≤ T →
              ∀ x∈fifthHigherCritical b (p τ) M m n q r,
                ∀ y∈fifthHigherCritical b (p τ) M m n q r,
                  10*secondBaseDiameter b r < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨B,hB,h⟩ := concrete_squareSchedule_start σ hσ M L hM hL
  let c := sixthStartConstant L
  let η := initialVelocityMargin/2
  have hη : 0 < η := div_pos initialVelocityMargin_pos (by norm_num)
  let P := 33/σ
  let Q := 4608/(c*η)
  let E := 2+1024/η
  refine ⟨max B (max P (max Q E)),hB.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbB : B≤b := (le_max_left _ _).trans hb
  have hbTail : max P (max Q E)≤b := (le_max_right _ _).trans hb
  have hbP : P≤b := (le_max_left _ _).trans hbTail
  have hbQ : Q≤b := (le_max_left _ _).trans ((le_max_right _ _).trans hbTail)
  have hbE : E≤b := (le_max_right _ _).trans ((le_max_right _ _).trans hbTail)
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,_,_,_,_,_,hA,hAM,hAb,_,hrlo,hrhi,hOld,hRat,hc,hd,hμ,hsub,D,hD⟩ :=
    h b hbB α hα
  let A := fourthSelfHorizon b M
  let d := fifthMixedCellRadius b M m n L
  let U := Ioo (v-2*d) (v+2*d)
  let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b (by linarith),τ)
  have hOne : 8*c*(b⁻¹)^A≤1 := by
    have hc₈ : c≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
    have hb₀ : 0 < b := by linarith
    have ht : (b⁻¹)^A≤1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc
      _ ≤ 8*(1/8:ℝ)*1 := mul_le_mul (mul_le_mul_of_nonneg_left hc₈ (by norm_num)) ht
        (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hA₀ : squareHorizon A 0=A := by simp [squareHorizon]
  have hd' : c*(b⁻¹)^(2*squareHorizon A 0)≤d := by simpa only [hA₀] using hd
  have hOne' : 8*c*(b⁻¹)^(squareHorizon A 0)≤1 := by simpa only [hA₀] using hOne
  obtain ⟨C,keep,_,left,right,hC,hpiece,hpair,hsep,hloss⟩ :=
    squareHorizon_relative_children b σ c η D hb' hσ hc hη
      (j := 0) (S := 2*M) (e := 1) hA (by omega) hAb hbP hbQ hbE hd' hOne' hrlo
      (show U⊆U from Subset.rfl) hα (fun (_ : Unit) _ => True) (fun _ _ => ⟨(),fun _ _ _ => trivial⟩)
  let retained := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
  have hloss' : volume (U \ retained) ≤ (4:ℝ≥0∞)⁻¹ * volume U := by
    simpa only [dyadicStageLoss,pow_zero,mul_one] using hloss
  have hUfin : volume U≠∞ := by unfold U; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hpos : 0 < volume retained := by
    by_contra! hno
    have hz : volume retained=0 := le_antisymm hno (zero_le _)
    have hcover : U⊆retained ∪ (U \ retained) := by
      intro u hu
      by_cases huR : u∈retained
      · exact Or.inl huR
      · exact Or.inr ⟨hu,huR⟩
    have hle : volume U ≤ volume retained+volume (U \ retained) :=
      (measure_mono hcover).trans (measure_union_le retained (U \ retained))
    rw [hz,zero_add] at hle
    have hh := ENNReal.mul_lt_mul_right hμ.ne' hUfin (ENNReal.inv_lt_one.mpr (by norm_num : (1:ℝ≥0∞)<4))
    have hlt : (4:ℝ≥0∞)⁻¹*volume U < volume U := by
      rw [mul_comm]
      exact hh.trans_eq (mul_one _)
    exact hlt.not_ge (hle.trans hloss')
  refine ⟨hb',m,n,q,r,v,C,keep,left,right,hC,hpiece,hpair,⟨hpos,hloss'⟩,?_⟩
  intro j hj τ hτ
  have hτU := (hpiece j).1 hτ
  have hs := (hsep j hj τ hτ).2
  rw [(hD τ hτU).1] at hs
  exact ⟨(hD τ hτU).2.1,hs⟩

#print axioms concrete_sixth_relative_self_partition

end
end AutonomousStrange.BaseProjective
