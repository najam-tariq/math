import NT.DynamicalSystems.BasinCrisis.NewtonStepLosses
import NT.DynamicalSystems.BasinCrisis.NewtonFixedPivotWidths
import NT.DynamicalSystems.BasinCrisis.NewtonFixedLiteralThirdPivot

namespace BasinCrisis
namespace CoupledNewtonData

open NewtonOldState
noncomputable section

/-- The outer analytic path is kept one elementary gap wider than
the current active strip. After the solve its new outer width is the
residual width, while the particular active width is the next mesh
point. -/
def newtonFiveOuter (s w : ℝ) (i : ℕ) : ℝ :=
  newtonMeshWidth s (6*w/5) i

def newtonFiveWork (s w : ℝ) (i k : ℕ) : ℝ :=
  newtonWorkWidth s w i 5 k

theorem newtonFiveOuter_next (s w : ℝ) (i : ℕ) :
    newtonFiveOuter s w (i+1) = newtonFiveWork s w i 4 := by
  unfold newtonFiveOuter newtonFiveWork newtonWorkWidth
  rw [newtonMesh_gap]
  unfold newtonMeshWidth
  rw [pow_succ]
  norm_num
  ring

theorem newtonFiveWork_lt_outer (s : ℝ) {w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w i 0 < newtonFiveOuter s w i := by
  rw [newtonFiveWork,newtonWorkWidth_outer]
  unfold newtonFiveOuter newtonMeshWidth
  have hh : 0 < w*(1/2:ℝ)^i := by positivity
  linarith

theorem newtonFiveWork_restart (s w : ℝ) (i : ℕ) :
    newtonFiveWork s w i 5 = newtonFiveWork s w (i+1) 0 := by
  rw [newtonFiveWork,newtonWorkWidth_inner s w i (by decide : 0 < (5:ℕ)),
    newtonFiveWork,newtonWorkWidth_outer]

private theorem newtonFive_gap_formula (s w : ℝ) (i k : ℕ) :
    newtonFiveWork s w i k-newtonFiveWork s w i (k+1) = (w/10)*(1/2:ℝ)^i := by
  rw [newtonFiveWork,newtonFiveWork,newtonWorkWidth_gap]
  norm_num
  ring

theorem newtonFiveWork_lt {s w : ℝ} (hw : 0 < w) (i k : ℕ) :
    newtonFiveWork s w i (k+1) < newtonFiveWork s w i k := by
  apply sub_pos.mp
  rw [newtonFive_gap_formula]
  positivity

theorem newtonFive_gap_le_one {s w : ℝ} (hw₁ : w ≤ 1) (i k : ℕ) :
    newtonFiveWork s w i k-newtonFiveWork s w i (k+1) ≤ 1 := by
  rw [newtonFive_gap_formula]
  have hpow : (1/2:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz : 0 ≤ (1/2:ℝ)^i := by positivity
  exact (mul_le_mul_of_nonneg_right (show w/10 ≤ 1 by linarith) hz).trans (by simpa using hpow)

theorem newtonFive_widths {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw₁ : w ≤ 1) (i : ℕ) :
    NewtonTopSolveWidths (newtonFiveWork s w i 0) (newtonFiveWork s w i 1) (newtonFiveWork s w i 2) ∧
    NewtonLogSolveWidths (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) (newtonFiveWork s w i 4) := by
  have h2 : 0 < newtonFiveWork s w i 2 := hs.trans
    (newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (2:ℕ) ≤ 5))
  have h4 : 0 < newtonFiveWork s w i 4 := hs.trans
    (newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (4:ℕ) ≤ 5))
  exact ⟨⟨h2,newtonFiveWork_lt hw i 1,newtonFiveWork_lt hw i 0,
    newtonFive_gap_le_one hw₁ i 0,newtonFive_gap_le_one hw₁ i 1⟩,
    ⟨h4,newtonFiveWork_lt hw i 3,newtonFiveWork_lt hw i 2,newtonFive_gap_le_one hw₁ i 3⟩⟩

theorem newtonFive_fixed_pivot_widths {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    (ha : s+w ≤ 1) (i : ℕ) :
    NewtonFixedPivotWidths (newtonFiveWork s w i 0) (3*s/4) (s/2) (s/4) ∧
    s/2 ≤ newtonFiveWork s w i 2 ∧ s/4 ≤ newtonFiveWork s w i 3 := by
  have h0 : s < newtonFiveWork s w i 0 :=
    newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (0:ℕ) ≤ 5)
  have hUpper : newtonFiveWork s w i 0 ≤ s+w := by
    rw [newtonFiveWork,newtonWorkWidth_outer]
    unfold newtonMeshWidth
    have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=i) (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)) hw.le
    linarith
  have h2 : s < newtonFiveWork s w i 2 :=
    newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (2:ℕ) ≤ 5)
  have h3 : s < newtonFiveWork s w i 3 :=
    newtonWorkWidth_above_fixed (s:=s) (n:=i) hw (by decide : 0 < (5:ℕ)) (by decide : (3:ℕ) ≤ 5)
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

/-- A single exponential budget dominates all Cauchy and cohomology
gaps and the actual ambient log-operator bound in this mesh. The
fixed ambient constants and pivot reciprocal enter only the
prefactor. -/
theorem newtonFive_cost_budget {s w γ ε ρ C : ℝ} (hw : 0 < w)
    (hγ : 0 < γ) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (p : ℕ) :
    ∃ K₀ : ℝ, 4 ≤ K₀ ∧ ∀ i : ℕ,
      let K := K₀*((2:ℝ)^(p+1))^i
      (2+ε ≤ K) ∧ (25*C ≤ K) ∧ (K⁻¹ ≤ ε/2) ∧
      (∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) p γ ≤ K) ∧
      (∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K) ∧
      (1/((newtonFiveOuter s w i-newtonFiveWork s w i 4)/2) ≤ K) ∧
      literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K := by
  let gap := w/10
  let G := newtonCohomologyLossConstant p γ / gap^(p+1)
  let A := 2/gap
  let L := (5/3)*(3+6*(2*ρ))*max (2*A) (8*C)
  let K₀ := max 4 (max (2+ε) (max (25*C) (max (2/ε) (max G (max A L)))))
  have hg : 0 < gap := by dsimp [gap]; positivity
  have hK₀ : 4 ≤ K₀ := le_max_left _ _
  have hK₀pos : 0 < K₀ := (by norm_num : (0:ℝ) < 4).trans_le hK₀
  refine ⟨K₀,hK₀,?_⟩
  intro i
  let a := (2:ℝ)^(p+1)
  let K := K₀*a^i
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hpow : 1 ≤ a^i := one_le_pow₀ ha
  have hKbase : K₀ ≤ K := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hK₀pos.le
  have hbase : (2:ℝ)^i ≤ a^i := by
    apply pow_le_pow_left₀ (by norm_num)
    unfold a
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 2)
  have hA : A ≤ K₀ := by
    unfold K₀
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hG : G ≤ K₀ := by
    unfold K₀
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hL : L ≤ K₀ := by
    unfold K₀
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))
  have hgaps (k : ℕ) : 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) = A*(2:ℝ)^i := by
    rw [newtonFive_gap_formula]
    change 1/(gap*(1/2:ℝ)^i/2) = _
    rw [one_div,div_eq_mul_inv,mul_inv,mul_inv,← inv_pow,show ((1/2:ℝ)⁻¹)=2 by norm_num]
    unfold A
    ring
  have hCo (k : ℕ) : newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) p γ =
      G*a^i := by
    unfold newtonGapCost newtonFiveWork
    have hl := newtonWorkWidth_gap_loss s w i k 5 (p+1)
    have he : (w/2)/(5:ℝ) = gap := by unfold gap; ring
    simp only [Nat.cast_ofNat] at hl
    rw [he] at hl
    change _ = newtonCohomologyLossConstant p γ / gap^(p+1)*a^i
    calc
      _ = newtonCohomologyLossConstant p γ *
          (1/(newtonWorkWidth s w i 5 k-newtonWorkWidth s w i 5 (k+1))^(p+1)) := by ring
      _ = _ := by rw [hl]; unfold a; ring
  have hInv : K⁻¹ ≤ ε/2 := by
    have hm : 2/ε ≤ K₀ := by
      unfold K₀
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have he := one_div_le_one_div_of_le (div_pos (by norm_num : (0:ℝ)<2) hε) (hm.trans hKbase)
    rw [show (1:ℝ)/(2/ε)=ε/2 by field_simp] at he
    simpa only [one_div] using he
  have hCauchy (k : ℕ) : 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K := by
    rw [hgaps]
    exact mul_le_mul hA hbase (by positivity) hK₀pos.le
  have hEpsBase : 2+ε ≤ K₀ := by unfold K₀; exact le_max_of_le_right (le_max_left _ _)
  have hCBase : 25*C ≤ K₀ := by
    unfold K₀
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  refine ⟨hEpsBase.trans hKbase,hCBase.trans hKbase,hInv,
    fun k => (hCo k).trans_le (mul_le_mul_of_nonneg_right hG (by positivity)),hCauchy,?_,?_⟩
  · have hOld : newtonFiveWork s w i 3 ≤ newtonFiveOuter s w i :=
      (newtonFiveWork_lt hw i 2).le.trans ((newtonFiveWork_lt hw i 1).le.trans
        ((newtonFiveWork_lt hw i 0).le.trans (newtonFiveWork_lt_outer s hw i).le))
    have hPos : 0 < (newtonFiveWork s w i 3-newtonFiveWork s w i 4)/2 :=
      half_pos (sub_pos.mpr (newtonFiveWork_lt hw i 3))
    exact (one_div_le_one_div_of_le hPos (by linarith)).trans (hCauchy 3)
  · unfold literalLogResponseCost
    have he : 2/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2) = (2*A)*(2:ℝ)^i := by
      rw [show (2:ℝ)/_ = 2*(1/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2)) by ring,hgaps]
      ring
    rw [he]
    have hi : (1:ℝ) ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
    have hl' : max ((2*A)*(2:ℝ)^i) (8*C) ≤ max (2*A) (8*C)*(2:ℝ)^i := by
      apply max_le
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have h8 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*C)
        rw [mul_one] at h8
        exact h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact ((mul_le_mul_of_nonneg_left hl' (by positivity)).trans_eq (by unfold L; ring)).trans
      (mul_le_mul hL hbase (by positivity) hK₀pos.le)

#print axioms newtonFiveOuter_next
#print axioms newtonFive_widths
#print axioms newtonFive_fixed_pivot_widths
#print axioms newtonFive_cost_budget

end
end CoupledNewtonData
end BasinCrisis
