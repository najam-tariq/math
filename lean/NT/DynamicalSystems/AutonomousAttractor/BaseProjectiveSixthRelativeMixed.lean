import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSixthMixedLabels

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The actual fifth moving family gives labelled sixth children
with self-separation and both mixed shifts on the same pieces.
The full parent loss and next radius use the uniform arithmetic. -/
theorem concrete_sixth_relative_mixed_partition (σ : ℝ) (hσ : 0 < σ)
    (M L : ℕ) (hM : 0 < M) (hL : 512*(M+2) ≤ L+1) :
    ∃ B : ℝ, 256 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let A := fourthSelfHorizon b M
        let T := squareHorizon A 2
        let d := fifthMixedCellRadius b M m n L
        let c := sixthStartConstant L
        let U := Ioo (v-2*d) (v+2*d)
        let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b (by linarith),τ)
        M < m ∧ m < n ∧ n < q ∧ q < r ∧ 40*(M+2) ≤ m ∧
        1024*q ≤ A ∧ 128*A ≤ r ∧ 2*scaleGapMultiplier 0*r ≤ squareHorizon A 1 ∧
        U⊆initialTwistWindow ∧ 65536≤A ∧ M+m+n+q+4≤A ∧
        (((M+2:ℕ):ℝ)/((L+1:ℕ):ℝ) + ((m+2:ℕ):ℝ)/((1024*m+1:ℕ):ℝ) +
          ((n+2:ℕ):ℝ)/((1024*n+1:ℕ):ℝ) + ((q+2:ℕ):ℝ)/((1024*q+1:ℕ):ℝ)) ≤ 1/40 ∧
        ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ℕ) (left right : Fin C→ℝ),
          0 < C ∧
          (∀ j, Ioo (left j) (right j)⊆U ∧
            c*(b⁻¹)^(2*squareHorizon A 1) ≤ (right j-left j)/4) ∧
          Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
          (let retained := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
           0 < volume retained ∧ volume (U \ retained)≤(4:ℝ≥0∞)⁻¹*volume U) ∧
          ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
            SquareScheduleReturn A 1 (label j) ∧ r < label j ∧
            SixthMixedSeedSeparation b (p τ) M m n q r (label j) ∧
            FifthOverlapOrbitControl b (p τ) M m n q r L (2*512*m) (2*512*n) (2*512*q) ∧
            thirdRegionSelfSeparation b (p τ) M m n A ∧
            (∀ k : ℕ, 0 < k → k ≤ squareHorizon A 1 →
              ∀ x∈fourthHigherCritical b (p τ) M m n q, ∀ y∈fourthHigherCritical b (p τ) M m n q,
                10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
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
  let G := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max B (max P (max Q (max E G))),hB.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbB : B≤b := (le_max_left _ _).trans hb
  have hbTail : max P (max Q (max E G))≤b := (le_max_right _ _).trans hb
  have hbP : P≤b := (le_max_left _ _).trans hbTail
  have hbQ : Q≤b := (le_max_left _ _).trans ((le_max_right _ _).trans hbTail)
  have hbEG : max E G ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hbTail)
  have hbE : E ≤ b := (le_max_left _ _).trans hbEG
  have hbG : G ≤ b := (le_max_right _ _).trans hbEG
  obtain ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime₂,htime₃,htime₄,hqA,_,hA,hAM,hAb,hrSupport,hrlo,hrhi,hOld,hRat,hc,hd,hμ,hsub,D,hD⟩ :=
    h b hbB α hα
  let A := fourthSelfHorizon b M
  let d := fifthMixedCellRadius b M m n L
  let U := Ioo (v-2*d) (v+2*d)
  let p (τ : ℝ) : Parameter := (α,scaleAnisotropy b (by linarith),τ)
  let e := 8*c*(b⁻¹)^A
  have hA₀ : squareHorizon A 0=A := by simp [squareHorizon]
  have hd' : c*(b⁻¹)^(2*squareHorizon A 0)≤d := by simpa only [hA₀] using hd
  have he' : 8*c*(b⁻¹)^(squareHorizon A 0)≤e := by rw [hA₀]
  have hwin : U⊆initialTwistWindow := fun _ hu => Ioo_subset_Icc_self (hsub hu)
  have hErr₂ : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) hbG
  let good (s : ℕ) (τ : ℝ) :=
    SquareScheduleReturn A 1 s ∧ r < s ∧ SixthMixedSeedSeparation b (p τ) M m n q r s
  have hlabel : ∀ t∈U, ∃ s, ∀ u∈U, |u-t|≤e → good s u := by
    intro t ht
    obtain ⟨s,hs,hrs,hmix⟩ := sixth_mixed_labels_on_fifth_cell b α hb' hM hm hn hq hr hL
      htime₂ htime₃ htime₄ hqA hrhi hA hAM hOld hRat isOpen_Ioo (convex_Ioo _ _) hwin hErr₂
      (fun τ hτ => (hD τ hτ).2) t ht
    exact ⟨s,fun u hu hnear => ⟨hs,hrs,hmix u hu hnear⟩⟩
  obtain ⟨C,keep,label,left,right,hC,hpiece,hpair,hsep,hloss⟩ :=
    squareHorizon_relative_children b σ c η D hb' hσ hc hη
      (j := 0) (S := 2*M) (e := e) hA (by omega) hAb hbP hbQ hbE hd' he' hrlo
      (show U⊆U from Subset.rfl) hα good hlabel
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
  refine ⟨hb',m,n,q,r,v,hm,hn,hq,hr,htime₂,hqA,hrSupport,hrhi,hwin,hA,hOld,hRat,C,keep,label,left,right,
    hC,hpiece,hpair,⟨hpos,hloss'⟩,?_⟩
  intro j hj τ hτ
  have hτU := (hpiece j).1 hτ
  obtain ⟨hlabel,hself⟩ := hsep j hj τ hτ
  obtain ⟨hreg,horbit,hself₃,hself₄⟩ := hD τ hτU
  rw [hreg] at hself
  exact ⟨hlabel.1,hlabel.2.1,hlabel.2.2,horbit,hself₃,hself₄,hself⟩

#print axioms concrete_sixth_relative_mixed_partition

end
end AutonomousStrange.BaseProjective
