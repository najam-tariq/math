import NT.DynamicalSystems.BasinCrisis.DescendedBandDerivative

namespace BasinCrisis

open Set Function Real
open scoped Topology

noncomputable section

abbrev CenterVector := ℝ×ℝ
abbrev LiftOperator := LiftState→L[ℝ] LiftState

def derivativeBlockA (D : LiftOperator) : ℝ := (D (1,0)).1
def derivativeBlockB (D : LiftOperator) : CenterVector→L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ CenterVector).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ CenterVector))
def derivativeBlockC (D : LiftOperator) : CenterVector := (D (1,0)).2
def derivativeBlockD (D : LiftOperator) : CenterVector→L[ℝ] CenterVector :=
  (ContinuousLinearMap.snd ℝ ℝ CenterVector).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ CenterVector))

@[simp] theorem derivativeBlockB_apply (D : LiftOperator) (v : CenterVector) :
    derivativeBlockB D v=(D (0,v)).1 := rfl

@[simp] theorem derivativeBlockD_apply (D : LiftOperator) (v : CenterVector) :
    derivativeBlockD D v=(D (0,v)).2 := rfl

theorem derivativeBlockA_continuous : Continuous derivativeBlockA :=
  continuous_fst.comp (ContinuousLinearMap.apply ℝ LiftState ((1:ℝ), (0:CenterVector))).continuous

theorem derivativeBlockB_continuous : Continuous derivativeBlockB :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem derivativeBlockC_continuous : Continuous derivativeBlockC :=
  continuous_snd.comp (ContinuousLinearMap.apply ℝ LiftState ((1:ℝ), (0:CenterVector))).continuous

theorem derivativeBlockD_continuous : Continuous derivativeBlockD :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- The extracted blocks are exactly the four blocks of the
given linear operator. -/
theorem derivative_block_decompose (D : LiftOperator) (x : LiftState) :
    D x=(derivativeBlockA D*x.1+derivativeBlockB D x.2,
      x.1 • derivativeBlockC D+derivativeBlockD D x.2) := by
  have H : x=x.1 • ((1:ℝ),(0:CenterVector))+(0,x.2) := by simp
  calc
    D x = D (x.1 • ((1:ℝ),(0:CenterVector))+(0,x.2)) := congrArg D H
    _ = x.1 • D (1,0)+D (0,x.2) := by rw [D.map_add,D.map_smul]
    _ = _ := by
      apply Prod.ext
      · change x.1*(D (1,0)).1+(D (0,x.2)).1=(D (1,0)).1*x.1+(D (0,x.2)).1
        rw [mul_comm x.1]
      · rfl

theorem derivativeBlockD_norm_sub_le (D E : LiftOperator) :
    ‖derivativeBlockD D-derivativeBlockD E‖≤‖D-E‖ := by
  refine (derivativeBlockD D-derivativeBlockD E).opNorm_le_bound (norm_nonneg _) fun v => ?_
  have h := (D-E).le_opNorm (0,v)
  rw [show ‖((0:ℝ),v)‖=‖v‖ by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]] at h
  exact (norm_snd_le ((D-E) (0,v))).trans h

/-- The three uniform errors of a C² lift on the literal
reference height interval. -/
structure UniformLiftJetNear (L R : LiftState→LiftState) (lo hi ρ : ℝ) : Prop where
  map_error : ∀ p : LiftState, p.2.2∈Icc lo hi → ‖L p-R p‖≤ρ
  first_error : ∀ p : LiftState, p.2.2∈Icc lo hi → ‖fderiv ℝ L p-fderiv ℝ R p‖≤ρ
  second_error : ∀ p : LiftState, p.2.2∈Icc lo hi →
    ‖fderiv ℝ (fderiv ℝ L) p-fderiv ℝ (fderiv ℝ R) p‖≤ρ

set_option maxHeartbeats 900000 in
/-- Common bounds on all four actual blocks, on the center
cone and on its full curvature estimate, for a C²
neighborhood at fixed sufficiently large degree. The shrinking
horizontal derivative and Hessian bounds are both the actual
error of the lift from the affine horizontal reference. -/
theorem uniform_reference_coupled_blocks (δ ν ε η μ lo hi : ℝ) :
    ∃ k₀ : ℕ, ∃ B : ℝ, 1≤B ∧ ∀ k≥k₀, 8*(B+1)≤4*(k:ℝ) ∧ ∃ H : ℝ,
      ∀ (L : LiftState→LiftState) {ρ : ℝ}, 0≤ρ → ρ≤1 →
      (∀ p : LiftState, p.2.2∈Icc lo hi →
        ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤ρ) →
      (∀ p : LiftState, p.2.2∈Icc lo hi →
        ‖fderiv ℝ (fderiv ℝ L) p-fderiv ℝ (fderiv ℝ (referenceRealLift k δ ν ε η μ)) p‖≤ρ) →
      HorizontalConeJetBounds L (liftProjection ⁻¹' physicalWindow lo hi) (4*(k:ℝ)) ρ B H ∧
      (∀ p∈liftProjection ⁻¹' physicalWindow lo hi, ∀ v : CenterVector, ‖v‖≤1 →
        |(fderiv ℝ (fderiv ℝ L) p (1,v) (1,v)).1|≤ρ) ∧
      ∀ p : LiftState, p.2.2∈Icc lo hi →
        8*(B+1)≤derivativeBlockA (fderiv ℝ L p) ∧
        ‖derivativeBlockB (fderiv ℝ L p)‖≤ρ ∧
        ‖derivativeBlockC (fderiv ℝ L p)‖≤B ∧
        ‖derivativeBlockD (fderiv ℝ L p)‖≤B := by
  let G := referenceCenterLift δ ν ε η μ
  obtain ⟨C,_,hC,_,hCenter⟩ := derivative_bounds_on_lift_band G (referenceCenterLift_contDiff δ ν ε η μ)
    (fun j l => ⟨((l:ℝ),0),referenceCenterLift_equivariant δ ν ε η μ j l⟩) lo hi
  let B := C+1
  have hB : 1≤B := by dsimp [B]; linarith only [hC]
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (8*(B+1))
  refine ⟨k₀,B,hB,fun k hk => ?_⟩
  let R := referenceRealLift k δ ν ε η μ
  let K := liftProjection ⁻¹' physicalWindow lo hi
  let Λ := 4*(k:ℝ)
  have hk' : (k₀:ℝ)≤k := by exact_mod_cast hk
  have hRoom : 8*(B+1)≤Λ := by dsimp [Λ]; linarith only [hk₀,hk',hB]
  have hΛ : 1 < Λ := by linarith only [hRoom,hB]
  obtain ⟨_,Q,_,hQ,hRef₂⟩ := derivative_bounds_on_lift_band R (referenceRealLift_contDiff k δ ν ε η μ)
    (fun j l => ⟨_,referenceRealLift_deck k δ ν ε η μ j l⟩) lo hi
  let H := Q+1
  refine ⟨hRoom,H,fun L ρ hρ hρ₁ hNear₁ hNear₂ => ?_⟩
  have hExpand (p : LiftState) (hp : p∈K) (v : CenterVector) (hv : ‖v‖≤1) :
      Λ≤(fderiv ℝ L p (1,v)).1 := by
    let T := fderiv ℝ L p-fderiv ℝ R p
    have hn : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    have hT := T.le_opNorm ((1:ℝ),v)
    rw [hn,mul_one] at hT
    have hh := (norm_fst_le (T (1,v))).trans (hT.trans (hNear₁ p hp))
    change |(fderiv ℝ L p (1,v)).1-(fderiv ℝ R p (1,v)).1|≤ρ at hh
    unfold R at hh
    rw [referenceRealLift_fderiv] at hh
    change |(fderiv ℝ L p (1,v)).1-(Λ+1)*1|≤ρ at hh
    linarith only [(abs_le.mp hh).1,hρ₁]
  have hDown (p : LiftState) (hp : p∈K) (u : LiftState) :
      ‖(fderiv ℝ L p u).2‖≤B*‖u‖ := by
    let T := fderiv ℝ L p-fderiv ℝ R p
    have hT := (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hNear₁ p hp) (norm_nonneg _))
    have hR : (fderiv ℝ R p u).2=fderiv ℝ G p u := by unfold R G; rw [referenceRealLift_fderiv]; rfl
    have hG := ((fderiv ℝ G p).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hCenter p hp).1 (norm_nonneg _))
    have he : (fderiv ℝ L p u).2=(T u).2+fderiv ℝ G p u := by
      rw [←hR]
      change _ = (fderiv ℝ L p u).2-(fderiv ℝ R p u).2+(fderiv ℝ R p u).2
      rw [sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_snd_le (T u)).trans hT) hG).trans (by
      dsimp [B]
      nlinarith only [mul_le_mul_of_nonneg_right hρ₁ (norm_nonneg u)]))
  have D₁ : HorizontalConeJetBounds L K Λ 1 B H := by
    refine ⟨hΛ,by norm_num,by linarith only [hB],by dsimp [H]; linarith only [hQ],?_,hExpand,?_,?_,?_,?_⟩
    · have hl : Λ≤Λ^2 := by
        simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hΛ.le (zero_lt_one.trans hΛ).le
      linarith only [hl,hRoom,hB]
    · intro p hp v hv
      have ht := hDown p hp ((1:ℝ),v)
      rw [show ‖((1:ℝ),v)‖=1 by rw [Prod.norm_mk,norm_one,max_eq_left hv],mul_one] at ht
      exact ht.trans ((by linarith only [hRoom,hB] : B≤Λ).trans (hExpand p hp v hv))
    · intro p hp v
      let T := fderiv ℝ L p-fderiv ℝ R p
      have hv : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
      have hT := (T.le_opNorm ((0:ℝ),v)).trans
        (mul_le_mul_of_nonneg_right ((hNear₁ p hp).trans hρ₁) (norm_nonneg _))
      rw [hv,one_mul] at hT
      have hk := (norm_fst_le (T (0,v))).trans hT
      change |(fderiv ℝ L p (0,v)).1-(fderiv ℝ R p (0,v)).1|≤‖v‖ at hk
      unfold R at hk
      rw [referenceRealLift_fderiv] at hk
      change |(fderiv ℝ L p (0,v)).1-(4*(k:ℝ)+1)*0|≤‖v‖ at hk
      simpa only [mul_zero,sub_zero,one_mul] using hk
    · intro p hp v
      have Ht := hDown p hp ((0:ℝ),v)
      rw [show ‖((0:ℝ),v)‖=‖v‖ by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]] at Ht
      exact Ht
    · intro p hp
      let U : LiftState→L[ℝ] LiftOperator := fderiv ℝ (fderiv ℝ L) p
      let V : LiftState→L[ℝ] LiftOperator := fderiv ℝ (fderiv ℝ R) p
      have he : U=(U-V)+V := (sub_add_cancel U V).symm
      calc
        ‖U‖ = ‖(U-V)+V‖ := congrArg norm he
        _ ≤ ‖U-V‖+‖V‖ := norm_add_le (U-V) V
        _ ≤ ρ+Q := add_le_add (hNear₂ p hp) (hRef₂ p hp).2
        _ ≤ H := by dsimp [H]; linarith only [hρ₁]
  obtain ⟨D,hHess⟩ := reference_sharpen_horizontal_defect k δ ν ε η μ L D₁ hρ hρ₁
    hNear₁ hNear₂
  refine ⟨D,hHess,fun p hp => ?_⟩
  refine ⟨hRoom.trans (hExpand p hp 0 (by simp)),?_ ,?_,?_⟩
  · exact (derivativeBlockB (fderiv ℝ L p)).opNorm_le_bound hρ (fun v => D.horizontalCross p hp v)
  · have hh := hDown p hp ((1:ℝ),(0:CenterVector))
    have hu : ‖((1:ℝ),(0:CenterVector))‖=1 := by simp [Prod.norm_mk]
    rw [hu,mul_one] at hh
    exact hh
  · exact (derivativeBlockD (fderiv ℝ L p)).opNorm_le_bound (by linarith only [hB])
      (fun v => D.centerBlock p hp v)

#print axioms derivative_block_decompose
#print axioms derivativeBlockD_norm_sub_le
#print axioms uniform_reference_coupled_blocks

end
end BasinCrisis
