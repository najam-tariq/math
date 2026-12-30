import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace AutonomousStrange.SeparatedExcursions

private theorem iterate_scalar_bound (c : ℝ) (hc : 0 ≤ c) (d : ℕ→ℝ)
    (a : ℕ) : ∀ j, (∀ k, a ≤ k → k < a+j → d (k+1) ≤ c*d k) →
      d (a+j) ≤ c^j*d a := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h
    have h' := ih (fun k h₁ h₂ => h k h₁ (by omega))
    have h'' := h (a+j) (by omega) (by omega)
    rw [show a+(j+1)=(a+j)+1 by omega]
    exact h''.trans ((mul_le_mul_of_nonneg_left h' hc).trans_eq (by rw [pow_succ]; ring))

/-- A bounded forcing term does not grow indefinitely under sparse
expanding excursions. Each mark permits R bad steps. After another
6R ordinary steps, the excess over 2K is at most K again. -/
theorem forced_excursion_envelope (b K : ℝ) (hb : 4 ≤ b) (hK : 0 ≤ K)
    {R n : ℕ} (hR : 0 < R) (d : ℕ→ℝ) (mark : ℕ→Prop)
    (hstart : d 0 ≤ 3*K)
    (hsep : ∀ i j, i < j → j < n → mark i → mark j → i+7*R ≤ j)
    (hglob : ∀ i < n, d (i+1)+K ≤ b^5*(d i+K))
    (hclean : ∀ i < n, (∀ j ≤ i, mark j → j+R ≤ i) → d (i+1) ≤ b⁻¹*d i+K) :
    ∀ k ≤ n, (∀ i < k, mark i → i+7*R ≤ k) → d k ≤ 3*K := by
  have hb₀ : 0 < b := by linarith
  have hq₀ : 0 ≤ b⁻¹ := by positivity
  have hq₁ : b⁻¹ ≤ (1/2:ℝ) := by
    rw [←one_div]
    exact (div_le_iff₀ hb₀).mpr (by linarith)
  let E (i : ℕ) := max 0 (d i-2*K)
  have hE (i : ℕ) (hi : i < n) (h : ∀ j ≤ i, mark j → j+R ≤ i) :
      E (i+1) ≤ b⁻¹*E i := by
    apply max_le (by positivity)
    have hh := hclean i hi h
    have hle := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (d i-2*K)) hq₀
    have hk := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 2*K by positivity)
    change d (i+1)-2*K ≤ _
    change b⁻¹*(d i-2*K) ≤ b⁻¹*E i at hle
    nlinarith only [hh,hle,hk]
  have hstay (i : ℕ) (hi : i < n) (h : ∀ j ≤ i, mark j → j+R ≤ i)
      (hd : d i ≤ 3*K) : d (i+1) ≤ 3*K := by
    have hh := hclean i hi h
    have he := mul_le_mul_of_nonneg_left hd hq₀
    have hk := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 3*K by positivity)
    nlinarith only [hh,he,hk,hK]
  have hrecovery (i : ℕ) (hi : i+7*R ≤ n) (hm : mark i) (hd : d i ≤ 3*K) :
      d (i+7*R) ≤ 3*K := by
    have hmany := iterate_scalar_bound (b^5) (by positivity) (fun j => d j+K) i R
      (fun j _ hj => hglob j (by omega))
    have ht : E (i+R) ≤ (b^5)^R*(4*K) := by
      apply max_le (by positivity)
      refine (show d (i+R)-2*K ≤ d (i+R)+K by linarith).trans ?_
      exact hmany.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hh : ∀ j, i+R ≤ j → j < (i+R)+6*R → E (j+1) ≤ b⁻¹*E j := by
      intro j hj₀ hj₁
      apply hE j (by omega)
      intro h hle hm'
      by_cases hs : h ≤ i
      · omega
      · have hsep' := hsep i h (by omega) (by omega) hm hm'
        omega
    have hp := (iterate_scalar_bound b⁻¹ hq₀ E (i+R) (6*R) hh).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
    have hpot : (b⁻¹)^(6*R)*(b^5)^R=(b⁻¹)^R := by
      calc
        _ = ((b⁻¹)^R*(b⁻¹)^(5*R))*(b^5)^R := by
          rw [← pow_add,show R+5*R=6*R by omega]
        _ = _ := by
          rw [mul_assoc,show (b⁻¹)^(5*R)*(b^5)^R=1 by
            rw [← pow_mul b,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hb₀.ne')],mul_one]
    have hsmall : (b⁻¹)^R ≤ (1/4:ℝ) := by
      have hi₄ : b⁻¹ ≤ (1/4:ℝ) := by
        rw [←one_div]
        exact (div_le_iff₀ hb₀).mpr (by linarith)
      exact (show (b⁻¹)^R ≤ (b⁻¹)^1 from
        pow_le_pow_of_le_one hq₀ (hq₁.trans (by norm_num)) hR).trans
        (by simpa only [pow_one] using hi₄)
    rw [show i+R+6*R=i+7*R by omega,←mul_assoc,hpot] at hp
    have hbound := hp.trans (mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 4*K by positivity))
    have he := le_max_right (0:ℝ) (d (i+7*R)-2*K)
    change d (i+7*R)-2*K ≤ E (i+7*R) at he
    linarith only [he,hbound]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hnone
    by_cases hz : k=0
    · simpa only [hz] using hstart
    by_cases hex : ∃ i < k, mark i ∧ i+7*R=k
    · obtain ⟨i,hi,hmark,he⟩ := hex
      have hd : d i ≤ 3*K := ih i hi (by omega) (fun j hj hjm =>
        hsep j i hj (by omega) hjm hmark)
      simpa only [he] using hrecovery i (he.symm ▸ hk) hmark hd
    · have hold (j : ℕ) (hj : j < k) (hm : mark j) : j+7*R ≤ k-1 := by
        have ha := hnone j hj hm
        by_contra! hbad
        exact hex ⟨j,hj,hm,by omega⟩
      have hd := ih (k-1) (by omega) (by omega) (fun j hj hm => hold j (by omega) hm)
      have hclean' : ∀ j ≤ k-1, mark j → j+R ≤ k-1 := by
        intro j hj hm
        have ht := hold j (by omega) hm
        omega
      simpa only [show k-1+1=k by omega] using hstay (k-1) (by omega) hclean' hd

#print axioms forced_excursion_envelope

end AutonomousStrange.SeparatedExcursions
