import NT.DynamicalSystems.BasinCrisis.TemperedPlaqueContraction
import Mathlib.Analysis.Seminorm

namespace BasinCrisis

open Function Set Real
open scoped Topology BasinCrisis

noncomputable section

/-- Along one orbit, tempering converts asymptotic center decay
into a contraction at every step in a sequence of norms. Their
distortion from the physical norm has the same age dependence. -/
theorem adapted_center_norm_of_shifted_products {X Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (G : X→X) (A : X→Z→L[ℝ] Z) (x : X)
    {C delay gamma beta : ℝ} (hC : 0≤C) (hBeta : 0<beta) (hGap : beta≤gamma)
    (hBound : ∀ j n : ℕ,
      ‖centerBlockProduct G A n ((G^[j]) x)‖≤C*exp (delay*(j:ℝ)-gamma*(n:ℝ))) :
    ∃ N : ℕ→Seminorm ℝ Z, exp (-beta)<1 ∧
      (∀ j v, ‖v‖≤N j v ∧ N j v≤C*exp (delay*(j:ℝ))*‖v‖) ∧
      ∀ j v, N (j+1) (A ((G^[j]) x) v)≤exp (-beta)*N j v := by
  let U (j n : ℕ) (v : Z) :=
    exp (beta*(n:ℝ))*‖centerBlockProduct G A n ((G^[j]) x) v‖
  let V (j : ℕ) (v : Z) := ⨆ n : ℕ, U j n v
  have hU (j n : ℕ) (v : Z) : U j n v≤C*exp (delay*(j:ℝ))*‖v‖ := by
    have hn := mul_le_mul_of_nonneg_right hGap (Nat.cast_nonneg n)
    calc
      U j n v ≤ exp (beta*(n:ℝ))*(C*exp (delay*(j:ℝ)-gamma*(n:ℝ))*‖v‖) :=
        mul_le_mul_of_nonneg_left (((centerBlockProduct G A n ((G^[j]) x)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hBound j n) (norm_nonneg v))) (exp_pos _).le
      _ = C*exp (beta*(n:ℝ)+(delay*(j:ℝ)-gamma*(n:ℝ)))*‖v‖ := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hn])) hC) (norm_nonneg v)
  have hB (j : ℕ) (v : Z) : BddAbove (range (fun n => U j n v)) :=
    ⟨_,forall_mem_range.mpr (fun n => hU j n v)⟩
  let N (j : ℕ) : Seminorm ℝ Z := Seminorm.of (V j)
    (fun v w => ciSup_le fun n => by
      have h := mul_le_mul_of_nonneg_left
        (norm_add_le (centerBlockProduct G A n ((G^[j]) x) v)
          (centerBlockProduct G A n ((G^[j]) x) w)) (exp_pos (beta*(n:ℝ))).le
      exact (show U j n (v+w)≤U j n v+U j n w by
        simpa only [U,ContinuousLinearMap.map_add,mul_add] using h).trans
          (add_le_add (le_ciSup (hB j v) n) (le_ciSup (hB j w) n)))
    (fun c v => by
      change (⨆ n : ℕ, U j n (c • v))=‖c‖*(⨆ n : ℕ, U j n v)
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
      congr 1 with n
      simp only [U,ContinuousLinearMap.map_smul,norm_smul]
      ring)
  refine ⟨N,exp_lt_one_iff.mpr (neg_neg_of_pos hBeta),fun j v => ⟨?_,ciSup_le fun n => hU j n v⟩,?_⟩
  · have h := le_ciSup (hB j v) 0
    change ‖v‖≤V j v
    simpa only [U,Nat.cast_zero,mul_zero,exp_zero,one_mul,
      centerBlockProduct,ContinuousLinearMap.id_apply] using h
  · intro j v
    change (⨆ n : ℕ, U (j+1) n (A ((G^[j]) x) v))≤exp (-beta)*V j v
    refine ciSup_le fun n => ?_
    have hEq : U (j+1) n (A ((G^[j]) x) v)=exp (-beta)*U j (n+1) v := by
      have he : centerBlockProduct G A (n+1) ((G^[j]) x) v=
          centerBlockProduct G A n ((G^[j+1]) x) (A ((G^[j]) x) v) := by
        rw [Nat.add_comm n 1,centerBlockProduct_split,ContinuousLinearMap.comp_apply,iterate_one,
          iterate_succ_apply']
        simp only [centerBlockProduct,iterate_zero_apply,ContinuousLinearMap.comp_id]
      simp only [U,he,←mul_assoc,Nat.cast_add,Nat.cast_one,←exp_add]
      congr 2
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (le_ciSup (hB j v) (n+1)) (exp_pos _).le

theorem RealizedBandCenterLaw.adapted_norm_of_shifted_lift {L : LiftState→LiftState}
    {F : State→State} {lo hi : ℝ} {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) (x : BandState lo hi)
    {C delay gamma beta : ℝ} (hC : 0≤C) (hBeta : 0<beta) (hGap : beta≤gamma)
    (hBound : ∀ (j n : ℕ) (p : LiftState) (hp : p.2.2∈Icc lo hi),
      liftProjection p=(((bandDynamics F lo hi hIn)^[j]) x).val →
      ‖D.liftOperator p hp n‖≤C*exp (delay*(j:ℝ)-gamma*(n:ℝ))) :
    let G := bandDynamics F lo hi hIn
    ∃ N : ℕ→Seminorm ℝ CenterVector, exp (-beta)<1 ∧
      (∀ j v, ‖v‖≤N j v ∧ N j v≤C*exp (delay*(j:ℝ))*‖v‖) ∧
      ∀ j v, N (j+1) (D.field ((G^[j]) x) v)≤exp (-beta)*N j v := by
  let G := bandDynamics F lo hi hIn
  refine adapted_center_norm_of_shifted_products G D.field x hC hBeta hGap fun j n => ?_
  obtain ⟨p,hp⟩ := liftProjection_openQuotient.surjective ((G^[j]) x).val
  have hpb : p.2.2∈Icc lo hi := by
    have ht := ((G^[j]) x).property
    rw [←hp] at ht
    exact ht
  have h := hBound j n p hpb hp
  rw [realized_center_operator_norm,
    show (⟨liftProjection p,hpb⟩ : BandState lo hi)=(G^[j]) x from Subtype.ext hp] at h
  exact h

#print axioms adapted_center_norm_of_shifted_products
#print axioms RealizedBandCenterLaw.adapted_norm_of_shifted_lift

end
end BasinCrisis
