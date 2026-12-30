import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveUniformReturnBudget

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- Bounds for a return label at one stage of the uniform
schedule. Its lower bound starts the strip-width proof and its
upper bound allows the chosen separation multiplier at the next
iteration. -/
def SquareScheduleReturn (A j q : ℕ) : Prop :=
  squareHorizon A (j+1)/(4*scaleGapMultiplier j)≤q ∧
    2*scaleGapMultiplier j*q ≤ squareHorizon A (j+1)

/-- Combine the common weighted return window with local
persistence. Given old pieces and their verified motion bounds,
the same return label works throughout the stated parameter
radius, simultaneously against all prior regions. -/
theorem squareHorizon_stable_mixed_choices {ι : Type*} [Fintype ι]
    (A j : ℕ) (hA : 65536 ≤ A) {U : Set ℝ} (e : ℝ)
    (J : ℝ→ι→InitialArcLabel→Set UnitAddCircle)
    (parent : ℝ→Set UnitAddCircle) (ω : UnitAddCircle)
    (R W Δ ε : ι→ℝ) (D s : ι→ℕ)
    (hsize : (∑ a,s a)+Fintype.card ι ≤ 2*squareHorizon A j)
    (hRatio : (∑ a, ((s a+2:ℕ):ℝ)/((D a+1:ℕ):ℝ))≤1/30)
    (hW : ∀ t∈U, ∀ a i, ∀ x∈J t a i, ∀ y∈J t a i, dist x y ≤ W a)
    (hgap : ∀ a, 2*R a+W a ≤ Δ a)
    (hret : ∀ t∈U, ∀ a, ∀ k : ℕ, 0 < k → k ≤ D a →
      ∀ x∈(⋃ i,J t a i), ∀ y∈(⋃ i,J t a i), Δ a < dist y (x+(k:ℤ) • ω))
    (hnest : ∀ u∈U, ∀ a, parent u ⊆ ⋃ i,J u a i)
    (hstable : ∀ a t u, t∈U → u∈U → |u-t|≤e → ∀ k : ℤ,
      (∀ x∈(⋃ i,J t a i), ∀ y∈(⋃ i,J t a i), R a < dist y (x+k • ω)) →
      ∀ x∈(⋃ i,J u a i), ∀ y∈(⋃ i,J u a i), ε a < dist y (x+k • ω)) :
    ∀ t∈U, ∃ q : ℕ, SquareScheduleReturn A j q ∧ (∀ a, s a < q) ∧
      ∀ u∈U, |u-t|≤e →
        ∀ a, mixedSeedGap (parent u) (⋃ i,J u a i) ω (s a) q (ε a)  := by
  intro t ht
  let T := 16*((∑ a,s a)+Fintype.card ι)
  let P := squareHorizon A (j+1)/(4*scaleGapMultiplier j)
  have hP := squareHorizon_return_lower A j hA
  have hTP : T ≤ P := by
    change 32*squareHorizon A j ≤ P at hP
    exact (show T≤32*squareHorizon A j by unfold T; omega).trans hP
  have hpos : 0 < squareHorizon A j := by unfold squareHorizon; positivity
  obtain ⟨m,hm,hwin⟩ := exists_common_clean_return_window_of_ratios (J t) ω R W Δ D s (P:ℤ)
    (hW t ht) hgap (hret t ht) hRatio
  let q := m.toNat
  have hcast : (q:ℤ)=m := Int.toNat_of_nonneg ((Int.natCast_nonneg P).trans hm.1)
  have hqP : P≤q := by
    exact_mod_cast (show (P:ℤ)≤(q:ℤ) by rw [hcast]; exact hm.1)
  have hqT : q≤P+T := by
    exact_mod_cast (show (q:ℤ)≤((P+T:ℕ):ℤ) by rw [hcast,Nat.cast_add]; exact hm.2)
  have hqH : 2*scaleGapMultiplier j*q ≤ squareHorizon A (j+1) := calc
    _ ≤ (2*scaleGapMultiplier j)*(2*P) := Nat.mul_le_mul_left _ (by omega)
    _ = P*(4*scaleGapMultiplier j) := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _
  refine ⟨q,⟨hqP,hqH⟩,?_,?_⟩
  · intro a
    have hs : s a ≤ ∑ c,s c := Finset.single_le_sum
      (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    change 32*squareHorizon A j ≤ P at hP
    omega
  · intro u hu hnear a
    apply mixedSeedGap_of_clean_window (hnest u hu a) ω (s a) (q:ℤ) (ε a)
    intro k hk
    rw [hcast] at hk
    exact hstable a t u ht hu hnear k (hwin a k hk)

#print axioms squareHorizon_stable_mixed_choices

end
end AutonomousStrange.BaseProjective
