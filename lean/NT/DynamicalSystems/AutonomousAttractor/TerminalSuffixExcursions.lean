import NT.DynamicalSystems.AutonomousAttractor.NestedExcursionCount
import NT.DynamicalSystems.AutonomousAttractor.FiniteExcursionProduct

namespace AutonomousStrange.SeparatedExcursions

open Set
open scoped BigOperators
noncomputable section

private theorem interval_mark_count (mark : ℕ→Prop) [DecidablePred mark]
    (lo hi D k : ℕ) (hD : 0 < D) (hlen : hi-lo+1 ≤ k)
    (hsep : ∀ i j, lo ≤ i → i < j → j ≤ hi → mark i → mark j → i+D ≤ j) :
    ((Finset.Icc lo hi).filter mark).card ≤ k/D+1 := by
  let mark' (i : ℕ) := lo+i ≤ hi ∧ mark (lo+i)
  let A := (Finset.Icc lo hi).filter mark
  let B := (Finset.range k).filter mark'
  have hcount : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (s := A) (t := B) (fun i : ℕ => i-lo) ?_ ?_
    · intro i hiA
      obtain ⟨h,him⟩ := Finset.mem_filter.mp hiA
      have hh := Finset.mem_Icc.mp h
      have hiK : i-lo<k := by omega
      have hsum : lo+(i-lo)=i := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiK,
        by change lo+(i-lo) ≤ hi ∧ mark (lo+(i-lo)); rw [hsum]; exact ⟨hh.2,him⟩⟩
    · intro i hi j hj h
      have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      change i-lo=j-lo at h
      omega
  exact hcount.trans (mark_count hD mark' (fun i j hij _ hi hj => by
    have hh := hsep (lo+i) (lo+j) (by omega) (by omega) hj.1 hi.2 hj.2
    omega))

def suffixCoveredIndices (mark : ℕ→Prop) (R t k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter (fun i => ∃ j, mark j ∧ j<t-k+i ∧ t-k+i<j+R)

private theorem mem_suffixCoveredIndices (mark : ℕ→Prop) (R t k i : ℕ) :
    i∈suffixCoveredIndices mark R t k ↔ i<k ∧ ∃ j, mark j ∧ j<t-k+i ∧ t-k+i<j+R := by
  classical
  rw [suffixCoveredIndices,Finset.mem_filter,Finset.mem_range]

/-- Count the steps in one terminal suffix covered by one mark
family. If the family contributes at all, the terminal gap forces
the suffix to be long enough to pay for the extra partial block. -/
theorem terminal_suffix_single_family_scaled (mark : ℕ→Prop) (R D t k : ℕ)
    (hR : 0 < R) (hD : 2*R ≤ D) (hk : k ≤ t)
    (hsep : ∀ i j, i < j → j < t → mark i → mark j → i+D ≤ j)
    (hEnd : ∀ i < t, mark i → i+D ≤ t) :
    D*(suffixCoveredIndices mark R t k).card ≤ 3*k*R := by
  classical
  let s := t-k
  let covered (i : ℕ) := ∃ j, mark j ∧ j < s+i ∧ s+i < j+R
  let B := (Finset.range k).filter covered
  let lo := s+1-R
  let hi := t-D
  let A := (Finset.Icc lo hi).filter mark
  change D*B.card ≤ 3*k*R
  by_cases hB : B.Nonempty
  · obtain ⟨i,hiB⟩ := hB
    obtain ⟨hiK,j,hjm,hji,hij⟩ := Finset.mem_filter.mp hiB
    have hik := Finset.mem_range.mp hiK
    have hjt : j < t := by dsimp [s] at hji; omega
    have hjEnd := hEnd j hjt hjm
    have hDk : D ≤ k+R := by dsimp [s] at hij; omega
    have hRk : R ≤ k := by omega
    have hDk' : D ≤ 2*k := by omega
    have hlohi : lo ≤ hi := by dsimp [lo,hi,s]; omega
    have hlen : hi-lo+1 ≤ k := by dsimp [lo,hi,s]; omega
    have hA : A.card ≤ k/D+1 := interval_mark_count mark lo hi D k (by omega) hlen
      (fun a b _ hab hb hma hmb => hsep a b hab (by dsimp [hi] at hb; omega) hma hmb)
    let C (j : ℕ) := Finset.Ico j (j+R)
    have hInject : B.card ≤ (A.biUnion C).card := by
      apply Finset.card_le_card_of_injOn (fun i => s+i)
      · intro i hiB'
        obtain ⟨hi',j,hjm,hji,hij⟩ := Finset.mem_filter.mp hiB'
        have hik := Finset.mem_range.mp hi'
        have hjt : j < t := by dsimp [s] at hji; omega
        have he := hEnd j hjt hjm
        have hA' : j∈A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by dsimp [lo]; omega,by dsimp [hi]; omega⟩,hjm⟩
        exact Finset.mem_biUnion.mpr ⟨j,hA',Finset.mem_Ico.mpr ⟨hji.le,hij⟩⟩
      · intro i _ j _ h
        change s+i=s+j at h
        omega
    have hLenC (j : ℕ) : (C j).card=R := by unfold C; rw [Nat.card_Ico]; omega
    have hBudget : B.card ≤ (k/D+1)*R := calc
      _ ≤ (A.biUnion C).card := hInject
      _ ≤ ∑ j ∈ A, (C j).card := Finset.card_biUnion_le
      _ = A.card*R := by simp [hLenC,nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hA
    have hDmul := Nat.div_mul_le_self k D
    calc
      _ ≤ D*((k/D+1)*R) := Nat.mul_le_mul_left _ hBudget
      _ = (k/D*D+D)*R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hnil : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hnil]

theorem terminal_suffix_single_family (mark : ℕ→Prop) (R D t k : ℕ)
    (hR : 0 < R) (hD : 80*R ≤ D) (hk : k ≤ t)
    (hsep : ∀ i j, i < j → j < t → mark i → mark j → i+D ≤ j)
    (hEnd : ∀ i < t, mark i → i+D ≤ t) :
    80*(suffixCoveredIndices mark R t k).card ≤ 3*k := by
  have hd := terminal_suffix_single_family_scaled mark R D t k hR (by omega) hk hsep hEnd
  apply Nat.le_of_mul_le_mul_right _ hR
  calc
    _ = (80*R)*(suffixCoveredIndices mark R t k).card := by ring
    _ ≤ D*(suffixCoveredIndices mark R t k).card := Nat.mul_le_mul_right _ hD
    _ ≤ _ := hd

/-- A finite number of levels can share the same terminal-suffix
budget. Only the sum of their recovery-to-gap fractions matters. -/
theorem terminal_suffix_family_budget {ι : Type*} [Fintype ι]
    (mark : ι→ℕ→Prop) (R D : ι→ℕ) (good : ℕ→Prop) (t k : ℕ) (hk : k≤t)
    (hR : ∀ a, 0 < R a) (hD : ∀ a, 2*R a≤D a)
    (hratio : (∑ a, (R a:ℝ)/(D a:ℝ))≤1/30)
    (hsep : ∀ a i j, i < j → j < t → mark a i → mark a j → i+D a ≤ j)
    (hEnd : ∀ a i, i < t → mark a i → i+D a ≤ t)
    (hgood : ∀ i ≤ t, ClearAt mark R i → good i) :
    10*badSteps k (fun i => good (t-k+i)) ≤ k := by
  classical
  let B (a : ι) := suffixCoveredIndices (mark a) (R a) t k
  have hCover : badStepIndices k (fun i => good (t-k+i)) ⊆ Finset.univ.biUnion B := by
    intro i hi
    obtain ⟨hiK,hiBad⟩ := (mem_badStepIndices k _ i).mp hi
    have hs : ∃ a j, mark a j ∧ j<t-k+i ∧ t-k+i<j+R a := by
      by_contra! hn
      exact hiBad (hgood (t-k+i) (by omega) (fun a j hj hjm => hn a j hjm hj))
    obtain ⟨a,j,hjm,hji,hiR⟩ := hs
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
      (mem_suffixCoveredIndices (mark a) (R a) t k i).mpr ⟨hiK,j,hjm,hji,hiR⟩⟩
  have hcNat : badSteps k (fun i => good (t-k+i)) ≤ ∑ a,(B a).card :=
    (Finset.card_le_card hCover).trans Finset.card_biUnion_le
  have hcReal : (badSteps k (fun i => good (t-k+i)):ℝ) ≤ ∑ a, ((B a).card:ℝ) := by
    exact_mod_cast hcNat
  have hB (a : ι) : ((B a).card:ℝ)≤3*(k:ℝ)*((R a:ℝ)/(D a:ℝ)) := by
    have hD₀ : 0 < (D a:ℝ) := by
      have hh := hD a
      have hp := hR a
      exact_mod_cast (by omega : 0 < D a)
    have hu := terminal_suffix_single_family_scaled (mark a) (R a) (D a) t k
      (hR a) (hD a) hk (hsep a) (hEnd a)
    have hc : (D a:ℝ)*((B a).card:ℝ) ≤ 3*(k:ℝ)*(R a:ℝ) := by exact_mod_cast hu
    rw [show 3*(k:ℝ)*((R a:ℝ)/(D a:ℝ))=(3*(k:ℝ)*(R a:ℝ))/(D a:ℝ) by ring]
    exact (le_div_iff₀ hD₀).mpr (by simpa only [mul_comm ((B a).card:ℝ) (D a:ℝ)] using hc)
  have hh : (badSteps k (fun i => good (t-k+i)):ℝ) ≤ (k:ℝ)/10 := by
    refine hcReal.trans ((Finset.sum_le_sum (fun a _ => hB a)).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
  exact_mod_cast (show 10*(badSteps k (fun i => good (t-k+i)):ℝ) ≤ (k:ℝ) by linarith only [hh])

/-- A terminal suffix of the two-level orbit also meets the tenth
budget. The endpoint gap absorbs the two partial mark blocks. -/
theorem terminal_suffix_two_level (mark : Bool→ℕ→Prop) (R D : Bool→ℕ)
    (good : ℕ→Prop) (t k : ℕ) (hk : k ≤ t)
    (hR : ∀ a, 0 < R a) (hD : ∀ a, 80*R a ≤ D a)
    (hsep : ∀ a i j, i < j → j < t → mark a i → mark a j → i+D a ≤ j)
    (hEnd : ∀ a i, i < t → mark a i → i+D a ≤ t)
    (hgood : ∀ i ≤ t, ClearAt mark R i → good i) :
    10*badSteps k (fun i => good (t-k+i)) ≤ k := by
  classical
  let B (a : Bool) := suffixCoveredIndices (mark a) (R a) t k
  have hB (a : Bool) : 80*(B a).card ≤ 3*k :=
    terminal_suffix_single_family (mark a) (R a) (D a) t k (hR a) (hD a) hk (hsep a) (hEnd a)
  have hCover : badStepIndices k (fun i => good (t-k+i)) ⊆ B false∪B true := by
    intro i hi
    obtain ⟨hiK,hiBad⟩ := (mem_badStepIndices k _ i).mp hi
    have hs : ∃ a j, mark a j ∧ j < t-k+i ∧ t-k+i < j+R a := by
      by_contra! hn
      exact hiBad (hgood (t-k+i) (by omega) (fun a j hj hjm => hn a j hjm hj))
    obtain ⟨a,j,hjm,hji,hiR⟩ := hs
    have hiB : i∈B a := (mem_suffixCoveredIndices (mark a) (R a) t k i).mpr ⟨hiK,j,hjm,hji,hiR⟩
    apply Finset.mem_union.mpr
    cases a
    · exact Or.inl hiB
    · exact Or.inr hiB
  have hcard := (Finset.card_le_card hCover).trans (Finset.card_union_le (B false) (B true))
  have hsum := add_le_add (hB false) (hB true)
  change 10*(badStepIndices k (fun i => good (t-k+i))).card ≤ k
  omega

#print axioms terminal_suffix_single_family
#print axioms terminal_suffix_family_budget
#print axioms terminal_suffix_two_level

end
end AutonomousStrange.SeparatedExcursions
