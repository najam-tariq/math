import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveCommonReturnWindow
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdSelfSeparation

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

def thirdCandidateSpan (m : ℕ) : ℕ := 32*(m+1)

/-- The level-zero charge is spread across its smaller aligned
blocks; the level-one enlarged candidate block fits in one block. -/
theorem third_window_card_budget (M m L K : ℕ)
    (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m) (hK : 64 ≤ K) :
    let T := thirdCandidateSpan m
    4*((T+2*M)/(L+1)+1)*(2*M+1)+4*((T+2*m)/(2*K*m+1)+1)*(2*m+1) < T+1 := by
  dsimp only
  let T := thirdCandidateSpan m
  let c₀ := 4*((T+2*M)/(L+1)+1)*(2*M+1)
  let c₁ := 4*((T+2*m)/(2*K*m+1)+1)*(2*m+1)
  have hmul : 20*(2*M+1) ≤ L+1 := by omega
  have hdiv := Nat.div_mul_le_self (T+2*M) (L+1)
  have h₀ : 5*c₀ ≤ T+2*M+40*(M+2) := by
    calc
      _ = ((T+2*M)/(L+1))*(20*(2*M+1))+20*(2*M+1) := by unfold c₀; ring
      _ ≤ ((T+2*M)/(L+1))*(L+1)+40*(M+2) :=
        add_le_add (Nat.mul_le_mul_left _ hmul) (by omega)
      _ ≤ _ := add_le_add hdiv le_rfl
  have hKm : 128*m ≤ 2*K*m := Nat.mul_le_mul_right _ (by omega)
  have h1div : (T+2*m)/(2*K*m+1)=0 :=
    Nat.div_eq_of_lt (by unfold T thirdCandidateSpan; omega)
  have h₁ : c₁=8*m+4 := by unfold c₁; rw [h1div]; ring
  change c₀+c₁ < T+1
  unfold T thirdCandidateSpan at h₀ ⊢
  omega

/-- Around every starting integer there is a short common block
containing a return time clean against both earlier levels. -/
theorem third_clean_windows_at (b α τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    {M m L K : ℕ} (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1) (htime : 40*(M+2) ≤ m) (hK : 64 ≤ K)
    (h₀ : ∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
      30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle))) (P : ℤ) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    let ω := (α:UnitAddCircle)
    firstHigherSelfSeparation b p M (2*K*m) →
    ∃ n∈Icc P (P+(thirdCandidateSpan m:ℤ)),
      (∀ k∈Icc (n-(M:ℤ)) (n+(M:ℤ)),
        ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 13/b < dist y (x+k • ω)) ∧
      ∀ k∈Icc (n-(m:ℤ)) (n+(m:ℤ)),
        ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
          4*firstHigherWidth b M < dist y (x+k • ω) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let ω := (α:UnitAddCircle)
  let w := firstHigherWidth b M
  let A (i : InitialArcLabel) := initialArc (initialBandRadius b) τ i
  let J (j : Bool) (i : InitialArcLabel) :=
    if j then firstHigherCritical b p M ∩ A i else A i
  let R (j : Bool) := if j then 4*w else 13/b
  let W (j : Bool) := if j then w else 3/b
  let δ (j : Bool) := if j then 10*w else 30/b
  let S (j : Bool) := if j then 2*K*m else L
  let h (j : Bool) := if j then m else M
  intro h₁
  have hA := firstCritical_four_arcs b τ hb hτ
  have hreg0 : (⋃ i,J false i)=firstCritical b τ := by simpa only [J,Bool.false_eq_true,if_false,A] using hA.symm
  have hreg1 : (⋃ i,J true i)=firstHigherCritical b p M := by
    ext θ
    constructor
    · intro ht
      obtain ⟨_,hh⟩ := mem_iUnion.mp ht
      exact hh.1
    · intro ht
      have hh := firstHigherCritical_subset_initial b p M ht
      rw [hA] at hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact mem_iUnion.mpr ⟨i,ht,hi⟩
  have hW (j : Bool) (i : InitialArcLabel) :
      ∀ x∈J j i, ∀ y∈J j i, dist x y ≤ W j := by
    cases j
    · exact fun _ hx _ hy => initialArc_dist_le b τ hb hτ i hx hy
    · exact fun _ hx _ hy => firstHigherCritical_exponential_base_width b α τ hb hτ hM
        (by
          intro n hn hnM x hx y hy he
          have hL : n ≤ L := by omega
          have hh := h₀ n hn hL x hx y hy
          rw [he,dist_self] at hh
          exact hh.not_ge (by positivity)) i hx.1 hy.1 hx.2 hy.2
  have hgap (j : Bool) : 2*R j+W j ≤ δ j := by
    cases j
    · change 2*(13/b)+3/b ≤ 30/b
      rw [show 2*(13/b)+3/b=29/b by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hb₀.le
    · change 2*(4*w)+w ≤ 10*w
      linarith only [(firstHigherWidth_pos b hb₀ M).le]
  have hret (j : Bool) (n : ℕ) (hn : 0 < n) (hnS : n ≤ S j) :
      ∀ x∈(⋃ i,J j i), ∀ y∈(⋃ i,J j i), δ j < dist y (x+(n:ℤ) • ω) := by
    cases j
    · rw [hreg0]
      exact h₀ n hn hnS
    · rw [hreg1]
      exact h₁ n hn hnS
  have hcount : (∑ j : Bool, 4*((thirdCandidateSpan m+2*h j)/(S j+1)+1)*(2*h j+1)) <
      thirdCandidateSpan m+1 := by
    rw [show (Finset.univ : Finset Bool)={false,true} by decide,
      Finset.sum_insert (by decide : false∉({true}:Finset Bool)),Finset.sum_singleton]
    exact third_window_card_budget M m L K hspace htime hK
  obtain ⟨n,hn,hs⟩ := exists_common_clean_return_window J ω R W δ S h P (thirdCandidateSpan m)
    hW hgap hret hcount
  refine ⟨n,hn,?_ ,?_⟩
  · have hh := hs false
    rw [hreg0] at hh
    exact hh
  · have hh := hs true
    rw [hreg1] at hh
    exact hh

#print axioms third_window_card_budget
#print axioms third_clean_windows_at

end
end AutonomousStrange.BaseProjective
