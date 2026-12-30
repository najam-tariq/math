import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthExclusion

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- One scaled charge estimate, with an arbitrary safety factor.
The additive part pays for an incomplete old block and the padding
at both ends of the candidate block. -/
theorem scaled_windowCharge_le (A T s D : ℕ) (hD : 4*A*(2*s+1) ≤ D+1) :
    A*windowCharge T s D ≤ T+2*s+4*A*(2*s+1) := by
  calc
    _ = ((T+2*s)/(D+1))*(4*A*(2*s+1))+4*A*(2*s+1) := by unfold windowCharge; ring
    _ ≤ ((T+2*s)/(D+1))*(D+1)+4*A*(2*s+1) :=
      add_le_add (Nat.mul_le_mul_left _ hD) le_rfl
    _ ≤ _ := add_le_add (Nat.div_mul_le_self _ _) le_rfl

/-- A reusable finite-family count from the scaled per-level
budget. The final inequality explicitly includes all boundary costs. -/
theorem windowCharge_sum_scaled_lt {ι : Type*} [Fintype ι] (A T : ℕ) (s D : ι→ℕ)
    (hA : 0 < A) (hD : ∀ a, 4*A*(2*s a+1) ≤ D a+1)
    (hsum : (∑ a, (T+2*s a+4*A*(2*s a+1))) < A*(T+1)) :
    (∑ a, windowCharge T (s a) (D a)) < T+1 := by
  have hu : A*(∑ a, windowCharge T (s a) (D a)) < A*(T+1) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun a _ => scaled_windowCharge_le A T (s a) (D a) (hD a)).trans_lt hsum
  exact Nat.lt_of_mul_lt_mul_left hu

def fifthCandidateSpan (q : ℕ) : ℕ := 64*(q+1)

theorem fifth_window_card_budget (M m n q L H Q F : ℕ) (hm : M < m) (hn : m < n) (hq : n < q)
    (hL : 40*(2*M+1) ≤ L+1) (hH : 40*(2*m+1) ≤ H+1)
    (hQ : 40*(2*n+1) ≤ Q+1) (hF : 40*(2*q+1) ≤ F+1) :
    let T := fifthCandidateSpan q
    windowCharge T M L + windowCharge T m H + windowCharge T n Q + windowCharge T q F < T+1 := by
  dsimp only
  let T := fifthCandidateSpan q
  have hh := windowCharge_sum_scaled_lt 10 T ![M,m,n,q] ![L,H,Q,F] (by decide) (by
    intro a
    fin_cases a
    · exact hL
    · exact hH
    · exact hQ
    · exact hF) (by
    rw [Fin.sum_univ_four]
    change (T+2*M+40*(2*M+1))+(T+2*m+40*(2*m+1))+(T+2*n+40*(2*n+1))+
      (T+2*q+40*(2*q+1)) < 10*(T+1)
    unfold T fifthCandidateSpan
    omega)
  rw [Fin.sum_univ_four] at hh
  exact hh

/-- A common fifth candidate avoids the windows centered on all
four earlier levels. The previous self-separation bounds hold for
the same twist used to obtain the candidate. -/
theorem fifth_clean_windows_at (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n q L K₁ K₂ K₃ : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n) (hq : n < q)
    (hspace : 80*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m) (hwidthTime : 40*(M+m+4) ≤ n)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (P : ℤ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let ω := (α:UnitAddCircle)
    FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) →
    thirdRegionSelfSeparation b p M m n (2*K₃*q) →
    ∃ v∈Icc P (P+(fifthCandidateSpan q:ℤ)),
      (∀ k∈Icc (v-(M:ℤ)) (v+(M:ℤ)),
        ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 13/b < dist y (x+k • ω)) ∧
      (∀ k∈Icc (v-(m:ℤ)) (v+(m:ℤ)),
        ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
          4*firstHigherWidth b M < dist y (x+k • ω)) ∧
      (∀ k∈Icc (v-(n:ℤ)) (v+(n:ℤ)),
        ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
          4*secondBaseDiameter b m < dist y (x+k • ω)) ∧
      (∀ k∈Icc (v-(q:ℤ)) (v+(q:ℤ)),
        ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
          4*secondBaseDiameter b n < dist y (x+k • ω)) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  let I₀ := firstCritical b τ
  let I₁ := firstHigherCritical b p M
  let I₂ := secondHigherCritical b p M m
  let I₃ := thirdHigherCritical b p M m n
  let w₁ := firstHigherWidth b M
  let w₂ := secondBaseDiameter b m
  let w₃ := secondBaseDiameter b n
  let old : Fin 4→Set UnitAddCircle := ![I₀,I₁,I₂,I₃]
  let J (j : Fin 4) (i : InitialArcLabel) := old j∩initialArc (initialBandRadius b) τ i
  let R : Fin 4→ℝ := ![13/b,4*w₁,4*w₂,4*w₃]
  let W : Fin 4→ℝ := ![3/b,w₁,w₂,w₃]
  let δ : Fin 4→ℝ := ![30/b,10*w₁,10*w₂,10*w₃]
  let D : Fin 4→ℕ := ![L,2*K₁*m,2*K₂*n,2*K₃*q]
  let h : Fin 4→ℕ := ![M,m,n,q]
  intro hc hs
  have h01 : I₁⊆I₀ := firstHigherCritical_subset_initial b p M
  have h12 : I₂⊆I₁ := secondHigherCritical_subset_first b p M m
  have h23 : I₃⊆I₂ := thirdHigherCritical_subset_second b p M m n
  have hreg (j : Fin 4) : (⋃ i,J j i)=old j := by
    have hj : old j⊆I₀ := by
      fin_cases j
      · exact Subset.rfl
      · exact h01
      · exact h12.trans h01
      · exact h23.trans (h12.trans h01)
    ext x
    constructor
    · intro hx
      obtain ⟨_,hh⟩ := mem_iUnion.mp hx
      exact hh.1
    · intro hx
      have hx₀ := hj hx
      change x∈firstCritical b τ at hx₀
      rw [firstCritical_four_arcs b τ hb hτ] at hx₀
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx₀
      exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have hmul₁ : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hmul₂ : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
  have hmul₃ : 128*q ≤ 2*K₃*q := Nat.mul_le_mul_right _ (by omega)
  have hH : 80*(m+2) ≤ 2*K₁*m+1 := by omega
  have hQ : 80*(n+2) ≤ 2*K₂*n+1 := by omega
  have ⟨hF₃,hB₃⟩ := thirdStrips_exponential_fiber_width b α τ hb hspace hH hwidthTime hc.earlier
  have hW (j : Fin 4) (i : InitialArcLabel) : ∀ x∈J j i, ∀ y∈J j i, dist x y ≤ W j := by
    fin_cases j
    · exact fun _ hx _ hy => initialArc_dist_le b τ hb hτ i hx.2 hy.2
    · exact fun _ hx _ hy => firstHigherCritical_exponential_base_width b α τ hb hτ hM
        hc.earlier.earlier.initial i hx.1 hy.1 hx.2 hy.2
    · exact secondHigherCritical_exponential_base_width b α τ hb hτ hM hm
        (by omega : 40*(M+2) ≤ L+1) htime i hc.earlier.earlier
    · exact thirdHigherCritical_exponential_base_width b α τ hb hτ hM hm hn hspace hH i
        hc.earlier hF₃ hB₃
  have hgap (j : Fin 4) : 2*R j+W j≤δ j := by
    fin_cases j
    · change 2*(13/b)+3/b ≤ 30/b
      rw [show 2*(13/b)+3/b=29/b by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hb₀.le
    · change 2*(4*w₁)+w₁ ≤ 10*w₁
      linarith only [(firstHigherWidth_pos b hb₀ M).le]
    · change 2*(4*w₂)+w₂ ≤ 10*w₂
      linarith only [(secondBaseDiameter_pos b hb₀ m).le]
    · change 2*(4*w₃)+w₃ ≤ 10*w₃
      linarith only [(secondBaseDiameter_pos b hb₀ n).le]
  have hret (j : Fin 4) (k : ℕ) (hk : 0 < k) (hkD : k≤D j) :
      ∀ x∈(⋃ i,J j i), ∀ y∈(⋃ i,J j i), δ j < dist y (x+(k:ℤ) • ω) := by
    rw [hreg j]
    fin_cases j
    · exact hc.separations.initialSelf k hk hkD
    · exact hc.separations.firstSelf k hk hkD
    · exact hc.separations.secondSelf k hk hkD
    · exact hs k hk hkD
  have hcount : (∑ j : Fin 4, 4*((fifthCandidateSpan q+2*h j)/(D j+1)+1)*(2*h j+1)) <
      fifthCandidateSpan q+1 := by
    rw [Fin.sum_univ_four]
    exact fifth_window_card_budget M m n q L (2*K₁*m) (2*K₂*n) (2*K₃*q)
      hm hn hq (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,hv,hclean⟩ := exists_common_clean_return_window J ω R W δ D h P (fifthCandidateSpan q)
    hW hgap hret hcount
  refine ⟨v,hv,?_,?_,?_,?_⟩
  · have hv₀ := hclean 0
    rw [hreg 0] at hv₀
    exact hv₀
  · have hv₁ := hclean 1
    rw [hreg 1] at hv₁
    exact hv₁
  · have hv₂ := hclean 2
    rw [hreg 2] at hv₂
    exact hv₂
  · have hv₃ := hclean 3
    rw [hreg 3] at hv₃
    exact hv₃

#print axioms scaled_windowCharge_le
#print axioms windowCharge_sum_scaled_lt
#print axioms fifth_window_card_budget
#print axioms fifth_clean_windows_at

end
end AutonomousStrange.BaseProjective
