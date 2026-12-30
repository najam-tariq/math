import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformScaleArithmetic

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The grid can be made small enough for the prescribed loss and
still large enough for the next radius invariant. The factor eight
converts the grid parameter to one quarter of a child interval's
length, using the lower half-grid length bound. -/
theorem squareHorizon_grid_lower (b c d e η : ℝ) {A S j : ℕ}
    (hb : 24 ≤ b) (hc : 0 < c) (hη : 0 < η)
    (hA : 65536 ≤ A) (hSA : 4*S≤A) (hAb : (A:ℝ)≤b^S)
    (hbη : 2+1024/η ≤ b)
    (hd : c*(b⁻¹)^(2*squareHorizon A j) ≤ d)
    (he : 8*c*(b⁻¹)^(squareHorizon A j) ≤ e) :
    let T := squareHorizon A (j+2)
    let κ := realDyadicStageLoss j
    8*c*(b⁻¹)^(2*squareHorizon A (j+1)) ≤
      min (d/2) (min e (κ*d*η/(2*η+1024*(T:ℝ)))) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let H := squareHorizon A j
  let H' := squareHorizon A (j+1)
  let T := squareHorizon A (j+2)
  let κ := realDyadicStageLoss j
  let t := b⁻¹
  let X := 8*c*t^(2*H')
  have ht₀ : 0 < t := inv_pos.mpr hb₀
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ hb₁
  have h8 : (8:ℝ)*t ≤ 1/2 := by
    change 8*b⁻¹ ≤ 1/2
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ hb₀).mpr
    linarith only [hb]
  have hH : 3 ≤ H := by
    have hA' : 3 ≤ A := by omega
    have hA'' : A ≤ A*2^j := by
      simpa only [mul_one] using Nat.mul_le_mul_left A (show 1 ≤ 2^j from pow_pos (by decide : 0 < (2:ℕ)) j)
    exact hA'.trans (hA''.trans (squareHorizon_ge_linear A j (by omega)))
  have hH' : 3*H ≤ H' := by
    change 3*H ≤ squareHorizon A (j+1)
    rw [squareHorizon_succ,pow_two]
    exact Nat.mul_le_mul_right _ hH
  have hκ : t^H ≤ κ := realDyadicStageLoss_ge_inv_pow A j b (by linarith) (by omega)
  have hdpos : 0 < d := (show 0 < c*t^(2*H) by positivity).trans_le hd
  have hTle : (T:ℝ) ≤ b^H := squareHorizon_next_exclusion_power A j S b hb₁ (by omega) hSA hAb
  have hDpos : 0 < 2*η+1024*(T:ℝ) := by positivity
  have hD : 2*η+1024*(T:ℝ) ≤ η*b^(H+1) := by
    have hbH : 1 ≤ b^H := one_le_pow₀ hb₁
    calc
      _ ≤ (2*η)*(b^H)+1024*b^H := add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbH (by positivity : 0 ≤ 2*η))
        (mul_le_mul_of_nonneg_left hTle (by norm_num))
      _ = (2+1024/η)*η*b^H := by field_simp <;> ring
      _ ≤ b*η*b^H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbη hη.le) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hnum : c*η*t^(3*H) ≤ κ*d*η := by
    calc
      _ = (t^H*(c*t^(2*H)))*η := by rw [show 3*H=H+2*H by omega,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hκ hd (by positivity) (realDyadicStageLoss_pos j).le) hη.le
  refine le_min ?_ (le_min ?_ ?_)
  · calc
      X ≤ 8*c*t^(2*H+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht₀.le ht₁ (by omega)) (by positivity)
      _ = (8*t)*(c*t^(2*H)) := by rw [pow_succ]; ring
      _ ≤ (1/2)*(c*t^(2*H)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ d/2 := (mul_le_mul_of_nonneg_left hd (by norm_num)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀.le ht₁ (by omega : H ≤ 2*H'))
      (by positivity : 0 ≤ 8*c)).trans he
  · calc
      X ≤ 8*c*t^(4*H+1+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht₀.le ht₁ (by omega)) (by positivity)
      _ = (8*t)*(c*t^(4*H+1)) := by rw [pow_succ]; ring
      _ ≤ c*t^(4*H+1) := by
        have h8' : 8*t ≤ 1 := h8.trans (by norm_num)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h8' (by positivity : 0 ≤ c*t^(4*H+1))
      _ = (c*η*t^(3*H))/(η*b^(H+1)) := by
        have hp : b^(H+1)≠0 := pow_ne_zero _ hb₀.ne'
        rw [show 4*H+1=(3*H)+(H+1) by omega,pow_add]
        simp only [t,inv_pow]
        field_simp <;> ring
      _ ≤ (c*η*t^(3*H))/(2*η+1024*(T:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hDpos hD
      _ ≤ _ := div_le_div_of_nonneg_right hnum hDpos.le

/-- A labelled partition whose kept pieces carry the same radius
invariant at the next squared horizon. The loss allowance is dyadic
and its hypotheses are uniform in the scale index. -/
theorem squareHorizon_relative_children {ι : Type*} {U : Set ℝ}
    (b σ c η : ℝ) {A S j q : ℕ} {s d e : ℝ}
    (D : MovingArcs U (secondBaseDiameter b q) η 2)
    (hb : 24 ≤ b) (hσ : 0 < σ) (hc : 0 < c) (hη : 0 < η)
    (hA : 65536 ≤ A) (hSA : 4*S≤A) (hAb : (A:ℝ)≤b^S)
    (hbσ : 33/σ ≤ b) (hbη : 4608/(c*η) ≤ b) (hbpad : 2+1024/η ≤ b)
    (hd : c*(b⁻¹)^(2*squareHorizon A j) ≤ d) (he : 8*c*(b⁻¹)^(squareHorizon A j) ≤ e)
    (hq : squareHorizon A (j+1)/(4*scaleGapMultiplier j) ≤ q)
    (hU : Ioo (s-2*d) (s+2*d)⊆U)
    {ω : UnitAddCircle} (hω : ω∈BaseDiophantine.good σ)
    (good : ι→ℝ→Prop)
    (hlabel : ∀ τ∈Ioo (s-2*d) (s+2*d), ∃ i,
      ∀ u∈Ioo (s-2*d) (s+2*d), |u-τ|≤e → good i u) :
    let parent := Ioo (s-2*d) (s+2*d)
    let T := squareHorizon A (j+2)
    ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ι) (left right : Fin C→ℝ),
      0 < C ∧
      (∀ a, Ioo (left a) (right a)⊆parent ∧
        c*(b⁻¹)^(2*squareHorizon A (j+1)) ≤ (right a-left a)/4) ∧
      Pairwise (fun a k => Disjoint (Ioo (left a) (right a)) (Ioo (left k) (right k))) ∧
      (∀ a, keep a=true → ∀ τ∈Ioo (left a) (right a),
        good (label a) τ ∧ ∀ k : ℕ, 0 < k → k ≤ T →
          ∀ x∈D.region τ, ∀ y∈D.region τ, 10*secondBaseDiameter b q < dist y (x+(k:ℤ) • ω)) ∧
      volume (parent \ ⋃ a, if keep a then Ioo (left a) (right a) else ∅) ≤
        dyadicStageLoss j*volume parent := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hd₀ : 0 < d := (by positivity : 0 < c*(b⁻¹)^(2*squareHorizon A j)).trans_le hd
  have he₀ : 0 < e := (by positivity : 0 < 8*c*(b⁻¹)^(squareHorizon A j)).trans_le he
  obtain ⟨hgap,hcost⟩ := squareHorizon_relative_width_bounds b σ c η hb hσ hc hη
    hA hSA hAb hbσ hbη hd hq
  obtain ⟨C,keep,label,left,right,hC,_,hpiece,hpair,hselected,hloss⟩ :=
    D.relative_exclusion_step hη (secondBaseDiameter_pos b hb₀ q).le hd₀ he₀
      (realDyadicStageLoss_pos j) hU hσ hω _ hgap hcost good hlabel
  have hδ := squareHorizon_grid_lower b c d e η hb hc hη hA hSA hAb hbpad hd he
  rw [realDyadicStageLoss_ofReal] at hloss
  refine ⟨C,keep,label,left,right,hC,?_,hpair,hselected,hloss⟩
  intro a
  exact ⟨(hpiece a).1,by linarith only [hδ,(hpiece a).2.1]⟩

#print axioms squareHorizon_grid_lower
#print axioms squareHorizon_relative_children

end
end AutonomousStrange.BaseProjective
