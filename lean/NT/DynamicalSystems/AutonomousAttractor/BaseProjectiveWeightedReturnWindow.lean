import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthCleanWindows

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- The cost of one old forbidden window is a density term plus
the cost of one last (possibly incomplete) aligned block. -/
theorem windowCharge_le_ratio (T s D : ℕ) :
    (windowCharge T s D:ℝ) ≤ (T+2*(s:ℝ))*(4*(2*(s:ℝ)+1)/(D+1))+4*(2*(s:ℝ)+1) := by
  have hd : 0 < (D:ℝ)+1 := by positivity
  have hdiv : (((T+2*s)/(D+1):ℕ):ℝ) ≤ (T+2*(s:ℝ))/(D+1) := by
    have hn := Nat.div_mul_le_self (T+2*s) (D+1)
    apply (le_div_iff₀ hd).mpr
    exact_mod_cast hn
  unfold windowCharge
  push_cast
  calc
    _ ≤ 4*((T+2*(s:ℝ))/(D+1)+1)*(2*(s:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hdiv le_rfl) (by norm_num))
        (by positivity)
    _ = _ := by ring

/-- The same summable spacing ratio used for terminal suffixes
pays for a common mixed-return window for any finite number of old
regions. The length grows only with their total window radii. -/
theorem windowCharge_sum_lt_of_recovery_ratios {ι : Type*} [Fintype ι]
    (s D : ι→ℕ)
    (h : (∑ a, ((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ)) ≤ 1/30) :
    let T := 16*((∑ a,s a)+Fintype.card ι)
    (∑ a,windowCharge T (s a) (D a)) < T+1 := by
  dsimp only
  let S : ℕ := ∑ a,s a
  let C := Fintype.card ι
  let T := 16*(S+C)
  let coeff (a : ι) : ℝ := 4*(2*(s a:ℝ)+1)/((D a:ℝ)+1)
  have hcoeff (a : ι) : 0 ≤ coeff a := by dsimp [coeff]; positivity
  have hden (a : ι) : 0 ≤ (D a:ℝ)+1 := by positivity
  have hratio : (∑ a,coeff a) ≤ 1/3 := by
    have he (a : ι) : coeff a ≤ 8*(((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ)) := by
      unfold coeff
      push_cast
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (hden a)
    have hs : (∑ a,coeff a) ≤ ∑ a,8*(((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ)) :=
      Finset.sum_le_sum (fun a _ => he a)
    rw [←Finset.mul_sum] at hs
    linarith only [hs,h]
  have hSm (a : ι) : s a ≤ S := Finset.single_le_sum
    (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hterm (a : ι) : (windowCharge T (s a) (D a):ℝ) ≤
      (T+2*(S:ℝ))*coeff a+(8*(s a:ℝ)+4) := by
    refine (windowCharge_le_ratio T (s a) (D a)).trans ?_
    have hs : (s a:ℝ)≤(S:ℝ) := by exact_mod_cast hSm a
    have h := mul_le_mul_of_nonneg_right (show (T:ℝ)+2*(s a:ℝ) ≤ T+2*(S:ℝ) by linarith only [hs])
      (hcoeff a)
    dsimp only [coeff] at h ⊢
    linarith only [h]
  have hSum : (∑ a, (windowCharge T (s a) (D a):ℝ)) ≤
      (T+2*(S:ℝ))/3+8*(S:ℝ)+4*(C:ℝ) := by
    refine (Finset.sum_le_sum (fun a _ => hterm a)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show (∑ a, (s a:ℝ)) = (S:ℝ) by unfold S; push_cast; rfl]
    have ht := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (T:ℝ)+2*(S:ℝ))
    change _ + (8*(S:ℝ)+(C:ℝ)*4) ≤ _
    linarith only [ht]
  have hnat : (∑ a,windowCharge T (s a) (D a)) ≤ T := by
    have hTr : (T:ℝ)=16*((S:ℝ)+(C:ℝ)) := by unfold T; push_cast; rfl
    have hc : 0 ≤ (C:ℝ) := by positivity
    have hs : 0 ≤ (S:ℝ) := by positivity
    have hf : (∑ a,(windowCharge T (s a) (D a):ℝ)) ≤ (T:ℝ) := by
      linarith only [hSum,hTr,hc,hs]
    exact_mod_cast hf
  exact hnat.trans_lt (Nat.lt_succ_self _)

/-- Choose a clean mixed window directly from the summable ratio
budget. The span has no fixed limit on the number of old regions. -/
theorem exists_common_clean_return_window_of_ratios {ι : Type*} [Fintype ι]
    (J : ι→InitialArcLabel→Set UnitAddCircle) (ω : UnitAddCircle)
    (R W Δ : ι→ℝ) (D s : ι→ℕ) (P : ℤ)
    (hW : ∀ a i, ∀ x∈J a i, ∀ y∈J a i, dist x y ≤ W a)
    (hgap : ∀ a, 2*R a+W a ≤ Δ a)
    (hret : ∀ a, ∀ k : ℕ, 0 < k → k ≤ D a →
      ∀ x∈(⋃ i,J a i), ∀ y∈(⋃ i,J a i), Δ a < dist y (x+(k:ℤ) • ω))
    (h : (∑ a, ((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ)) ≤ 1/30) :
    let T := 16*((∑ a,s a)+Fintype.card ι)
    ∃ m∈Icc P (P+(T:ℤ)), ∀ a, ∀ k∈Icc (m-(s a:ℤ)) (m+(s a:ℤ)),
      ∀ x∈(⋃ i,J a i), ∀ y∈(⋃ i,J a i), R a < dist y (x+k • ω) := by
  dsimp only
  exact exists_common_clean_return_window J ω R W Δ D s P _ hW hgap hret
    (windowCharge_sum_lt_of_recovery_ratios s D h)

#print axioms windowCharge_le_ratio
#print axioms windowCharge_sum_lt_of_recovery_ratios
#print axioms exists_common_clean_return_window_of_ratios

end
end AutonomousStrange.BaseProjective
