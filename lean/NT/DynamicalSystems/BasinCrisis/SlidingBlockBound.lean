import NT.DynamicalSystems.BasinCrisis.SubadditiveShortBlocks

namespace BasinCrisis

open Function Finset
open scoped BigOperators

set_option maxHeartbeats 950000 in
/-- Average all placements of the first complete block. The moving
sum of suffix costs loses one terminal term at each step. Both end
errors are controlled by the maximum cost per iterate. -/
theorem sliding_block_bound {X : Type*} (T : X→X)
    (B : ℕ→X→ℝ) {C : ℝ} (hC : 0≤C)
    (hLo : ∀ n x, 0≤B n x) (hHi : ∀ n x, B n x≤C*(n:ℝ))
    (hSub : ∀ i j x, B (i+j) x≤B i x+B j ((T^[i]) x))
    {q : ℕ} (hq : 0<q) (n : ℕ) (x : X) :
    B n x ≤ birkhoffSum T (B q) n x / (q:ℝ) + 2*C*(q:ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero hq.ne' with ⟨k,rfl⟩
  let W (n : ℕ) (x : X) := ∑ i ∈ range (k+1), B (n-i) ((T^[i]) x)
  let N : ℝ := (k:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  have hCast (i : ℕ) (hi : i≤k+1) : (i:ℝ)≤N := by
    dsimp [N]
    exact_mod_cast hi
  have hSumPos (n : ℕ) (x : X) : 0≤birkhoffSum T (B (k+1)) n x :=
    sum_nonneg (fun _ _ => hLo _ _)
  have hShort (n : ℕ) (hn : n≤k+1) (x : X) : W n x≤N*(C*N) := by
    calc
      W n x ≤ ∑ _i ∈ range (k+1), C*N :=
        sum_le_sum fun i _ => (hHi _ _).trans (mul_le_mul_of_nonneg_left
          (hCast (n-i) ((Nat.sub_le _ _).trans hn)) hC)
      _ = _ := by simp [N, nsmul_eq_mul]
  have hRoll (n : ℕ) (hn : k≤n) (x : X) :
      W (n+1) x≤B (k+1) x+W n (T x) := by
    have h₁ : W (n+1) x=B (n+1) x+
        ∑ i ∈ range k, B (n-i) ((T^[i+1]) x) := by
      simp only [W]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right,Nat.sub_zero,iterate_zero_apply]
      ac_rfl
    have h₂ : W n (T x)= (∑ i ∈ range k, B (n-i) ((T^[i+1]) x))+
        B (n-k) ((T^[k+1]) x) := by
      simp only [W,Finset.sum_range_succ,iterate_succ_apply]
    rw [h₁,h₂]
    have hh := hSub (k+1) (n-k) x
    rw [show k+1+(n-k)=n+1 by omega] at hh
    linarith only [hh]
  have hW (n : ℕ) (x : X) : W n x≤birkhoffSum T (B (k+1)) n x+N*(C*N) := by
    induction n generalizing x with
    | zero => simpa only [birkhoffSum,range_zero,sum_empty,zero_add] using
        hShort 0 (Nat.zero_le _) x
    | succ n ih =>
      by_cases hn : k≤n
      · have hs := birkhoffSum_add T (B (k+1)) 1 n x
        simp only [birkhoffSum,Finset.range_one,Finset.sum_singleton,iterate_zero_apply,
          iterate_one] at hs
        change birkhoffSum T (B (k+1)) (1+n) x =
          B (k+1) x + birkhoffSum T (B (k+1)) n (T x) at hs
        rw [Nat.add_comm 1 n] at hs
        linarith only [hRoll n hn x,ih (T x),hs]
      · exact (hShort (n+1) (by omega) x).trans (le_add_of_nonneg_left (hSumPos _ _))
  have hEach (i : ℕ) (hi : i∈range (k+1)) : B n x≤ B (n-i) ((T^[i]) x)+C*N := by
    have hi' := mem_range.mp hi
    by_cases hin : i≤n
    · have hh := hSub i (n-i) x
      rw [Nat.add_sub_of_le hin] at hh
      have hu := (hHi i x).trans (mul_le_mul_of_nonneg_left (hCast i hi'.le) hC)
      linarith only [hh,hu]
    · have hu := (hHi n x).trans (mul_le_mul_of_nonneg_left (hCast n (by omega)) hC)
      linarith only [hu,hLo (n-i) ((T^[i]) x)]
  have hAll := sum_le_sum (s:=range (k+1)) (fun i hi => hEach i hi)
  simp only [Finset.sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hAll
  change N*B n x≤W n x+N*(C*N) at hAll
  have hB : N*B n x≤birkhoffSum T (B (k+1)) n x+N*(2*C*N) := by
    nlinarith only [hAll,hW n x]
  have hq' : ((k+1:ℕ):ℝ)=N := by simp [N]
  rw [hq']
  calc
    B n x ≤ (birkhoffSum T (B (k+1)) n x+N*(2*C*N))/N :=
      (le_div_iff₀ hN).mpr (by rwa [mul_comm])
    _ = _ := by field_simp [hN.ne']

#print axioms sliding_block_bound

end BasinCrisis
