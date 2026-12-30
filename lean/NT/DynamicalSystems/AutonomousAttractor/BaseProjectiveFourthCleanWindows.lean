import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthExclusion
import Mathlib.Data.Fin.VecNotation

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

def fourthCandidateSpan (n : ℕ) : ℕ := 64*(n+1)

def windowCharge (T s D : ℕ) : ℕ := 4*((T+2*s)/(D+1)+1)*(2*s+1)

/-- Bound the charge of one old level, including one extra aligned
block regardless of where the common candidate block starts. -/
theorem five_windowCharge_le (T s D : ℕ) (hD : 20*(2*s+1) ≤ D+1) :
    5*windowCharge T s D ≤ T+2*s+20*(2*s+1) := by
  calc
    _ = ((T+2*s)/(D+1))*(20*(2*s+1))+20*(2*s+1) := by unfold windowCharge; ring
    _ ≤ ((T+2*s)/(D+1))*(D+1)+20*(2*s+1) :=
      add_le_add (Nat.mul_le_mul_left _ hD) le_rfl
    _ ≤ _ := add_le_add (Nat.div_mul_le_self _ _) le_rfl

/-- Three old levels fit in a single window of length 64(n+1).
No assumption says the enlarged window fits in a single old block. -/
theorem fourth_window_card_budget (M m n L H Q : ℕ) (hm : M < m) (hn : m < n)
    (hL : 20*(2*M+1) ≤ L+1) (hH : 20*(2*m+1) ≤ H+1) (hQ : 20*(2*n+1) ≤ Q+1) :
    let T := fourthCandidateSpan n
    windowCharge T M L + windowCharge T m H + windowCharge T n Q < T+1 := by
  dsimp only
  have h₀ := five_windowCharge_le (fourthCandidateSpan n) M L hL
  have h₁ := five_windowCharge_le (fourthCandidateSpan n) m H hH
  have h₂ := five_windowCharge_le (fourthCandidateSpan n) n Q hQ
  unfold fourthCandidateSpan at *
  omega

private theorem union_inter_initial_arcs (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (J : Set UnitAddCircle) (hJ : J⊆firstCritical b τ) :
    (⋃ i : InitialArcLabel, J∩initialArc (initialBandRadius b) τ i)=J := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,hh⟩ := mem_iUnion.mp hx
    exact hh.1
  · intro hx
    have hh := hJ hx
    rw [firstCritical_four_arcs b τ hb hτ] at hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact mem_iUnion.mpr ⟨i,hx,hi⟩

/-- Simultaneously avoid the three earlier levels in their own
window radii around one common candidate fourth return. -/
theorem fourth_clean_windows_at (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m n L K₁ K₂ : ℕ} (hM : 0 < M) (hm : M < m) (hn : m < n)
    (hspace : 80*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (P : ℤ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let ω := (α:UnitAddCircle)
    SecondOverlapOrbitControl b p M m L →
    ThirdSeedSeparationData b p M m n L (2*K₁*m) (2*K₂*n) →
    ∃ q∈Icc P (P+(fourthCandidateSpan n:ℤ)),
      (∀ k∈Icc (q-(M:ℤ)) (q+(M:ℤ)),
        ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 13/b < dist y (x+k • ω)) ∧
      (∀ k∈Icc (q-(m:ℤ)) (q+(m:ℤ)),
        ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
          4*firstHigherWidth b M < dist y (x+k • ω)) ∧
      (∀ k∈Icc (q-(n:ℤ)) (q+(n:ℤ)),
        ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
          4*secondBaseDiameter b m < dist y (x+k • ω)) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  let I₀ := firstCritical b τ
  let I₁ := firstHigherCritical b p M
  let I₂ := secondHigherCritical b p M m
  let w₁ := firstHigherWidth b M
  let w₂ := secondBaseDiameter b m
  let old : Fin 3→Set UnitAddCircle := ![I₀,I₁,I₂]
  let J (j : Fin 3) (i : InitialArcLabel) := old j∩initialArc (initialBandRadius b) τ i
  let R : Fin 3→ℝ := ![13/b,4*w₁,4*w₂]
  let W : Fin 3→ℝ := ![3/b,w₁,w₂]
  let δ : Fin 3→ℝ := ![30/b,10*w₁,10*w₂]
  let D : Fin 3→ℕ := ![L,2*K₁*m,2*K₂*n]
  let h : Fin 3→ℕ := ![M,m,n]
  intro hc hs
  have h01 : I₁⊆I₀ := firstHigherCritical_subset_initial b p M
  have h12 : I₂⊆I₁ := secondHigherCritical_subset_first b p M m
  have hreg (j : Fin 3) : (⋃ i,J j i)=old j := by
    apply union_inter_initial_arcs b τ hb hτ
    fin_cases j
    · exact Subset.rfl
    · exact h01
    · exact h12.trans h01
  have hW (j : Fin 3) (i : InitialArcLabel) : ∀ x∈J j i, ∀ y∈J j i, dist x y ≤ W j := by
    fin_cases j
    · exact fun _ hx _ hy => initialArc_dist_le b τ hb hτ i hx.2 hy.2
    · exact fun _ hx _ hy => firstHigherCritical_exponential_base_width b α τ hb hτ hM
        hc.initial i hx.1 hy.1 hx.2 hy.2
    · exact secondHigherCritical_exponential_base_width b α τ hb hτ hM hm
        (by omega : 40*(M+2) ≤ L+1) htime i hc
  have hgap (j : Fin 3) : 2*R j+W j≤δ j := by
    fin_cases j
    · change 2*(13/b)+3/b ≤ 30/b
      rw [show 2*(13/b)+3/b=29/b by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hb₀.le
    · change 2*(4*w₁)+w₁ ≤ 10*w₁
      linarith only [(firstHigherWidth_pos b hb₀ M).le]
    · change 2*(4*w₂)+w₂ ≤ 10*w₂
      linarith only [(secondBaseDiameter_pos b hb₀ m).le]
  have hret (j : Fin 3) (k : ℕ) (hk : 0 < k) (hkD : k≤D j) :
      ∀ x∈(⋃ i,J j i), ∀ y∈(⋃ i,J j i), δ j < dist y (x+(k:ℤ) • ω) := by
    rw [hreg j]
    fin_cases j
    · exact hs.initialSelf k hk hkD
    · exact hs.firstSelf k hk hkD
    · exact hs.secondSelf k hk hkD
  have hL' : 20*(2*M+1) ≤ L+1 := by omega
  have hH : 20*(2*m+1) ≤ 2*K₁*m+1 := by
    have hmul : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hQ : 20*(2*n+1) ≤ 2*K₂*n+1 := by
    have hmul : 128*n ≤ 2*K₂*n := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcount : (∑ j : Fin 3, 4*((fourthCandidateSpan n+2*h j)/(D j+1)+1)*(2*h j+1)) <
      fourthCandidateSpan n+1 := by
    rw [Fin.sum_univ_three]
    exact fourth_window_card_budget M m n L (2*K₁*m) (2*K₂*n) hm hn hL' hH hQ
  obtain ⟨q,hq,hclean⟩ := exists_common_clean_return_window J ω R W δ D h P (fourthCandidateSpan n)
    hW hgap hret hcount
  refine ⟨q,hq,?_ ,?_ ,?_⟩
  · have hh := hclean 0
    rw [hreg 0] at hh
    exact hh
  · have hh := hclean 1
    rw [hreg 1] at hh
    exact hh
  · have hh := hclean 2
    rw [hreg 2] at hh
    exact hh

#print axioms five_windowCharge_le
#print axioms fourth_window_card_budget
#print axioms fourth_clean_windows_at

end
end AutonomousStrange.BaseProjective
