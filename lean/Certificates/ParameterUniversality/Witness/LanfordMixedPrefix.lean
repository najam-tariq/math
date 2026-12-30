import Witness.LanfordNonlinearOrbitComparison

namespace FeigenbaumTangency
open Function
noncomputable section

/-- The state magnitude and the initial separation are independent.
A mixed defect preserves the separation scale all along a small
finite prefix, even for arbitrarily small separation. -/
theorem scaled_mixed_prefix {lam K : ℝ} (hLam : 1<lam) (hK : 0≤K) :
    ∃ η>0, ∀ (X : ℕ→ℝ) (S D : ℝ) (n : ℕ),
      0≤S → 0≤D → lam^n*S≤η → X 0≤D →
      (∀ k<n, X (k+1)≤lam*X k+K*(lam^k*S)*X k) →
      ∀ k≤n, X k≤2*lam^k*D := by
  let C := 2*K/(lam*(lam-1))
  let η := 1/(C+1)
  have hlam : 0<lam := zero_lt_one.trans hLam
  have hDen : 0<lam*(lam-1) := mul_pos hlam (sub_pos.mpr hLam)
  have hC : 0≤C := div_nonneg (mul_nonneg (by norm_num) hK) hDen.le
  have hCp : 0<C+1 := by linarith only [hC]
  have hId : C*lam*(lam-1)=2*K := by
    dsimp only [C]
    rw [mul_assoc,div_mul_cancel₀ _ hDen.ne']
  refine ⟨η,div_pos one_pos hCp,?_⟩
  intro X S D n hS hD hScale hX hStep
  let B := fun k : ℕ => lam^k*(D+C*S*D*(lam^k-1))
  have hEnv (k : ℕ) (hk : k≤n) : B k≤2*lam^k*D := by
    have hs := (mul_le_mul_of_nonneg_right (pow_right_mono₀ hLam.le hk) hS).trans hScale
    have hE : C*S*(lam^k-1)≤1 := by
      calc
        _ ≤ C*S*lam^k := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hS)
        _ = C*(lam^k*S) := by ring
        _ ≤ C*η := mul_le_mul_of_nonneg_left hs hC
        _ ≤ 1 := by dsimp only [η]; rw [mul_one_div,div_le_one₀ hCp]; linarith
    calc
      B k = lam^k*(D*(1+C*S*(lam^k-1))) := by dsimp [B]; ring
      _ ≤ lam^k*(D*2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hE]) hD) (pow_nonneg hlam.le _)
      _ = _ := by ring
  have hB (k : ℕ) (hk : k≤n) : X k≤B k := by
    induction k with
    | zero => simpa only [B,pow_zero,one_mul,sub_self,mul_zero,add_zero] using hX
    | succ k ih =>
      have hkn := (Nat.le_succ k).trans hk
      have hOld := ih hkn
      have hUpper := hOld.trans (hEnv k hkn)
      calc
        _ ≤ lam*X k+K*(lam^k*S)*X k := hStep k (by omega)
        _ ≤ lam*B k + K*(lam^k*S)*(2*lam^k*D) :=
          add_le_add (mul_le_mul_of_nonneg_left hOld hlam.le)
            (mul_le_mul_of_nonneg_left hUpper (by positivity))
        _ = B (k+1) := by
          dsimp only [B]
          rw [pow_succ]
          linear_combination -(lam^k)^2*S*D*hId
  exact fun k hk => (hB k hk).trans (hEnv k hk)

/-- The mixed one-return defect sums on the weak space once the
pair has a suitable growth gauge. The bound scales linearly with
the initial separation, rather than just with its distance to the base. -/
theorem iterate_mixed_secant_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) {lam P K : ℝ} (hLam : 1<lam) (hP₀ : 0≤P) (hK : 0≤K)
    (hP : ∀ x : X, ∀ n : ℕ, ‖(A^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ η>0, ∀ (T : ℕ→ℝ) (y : ℕ→X) (S D : ℝ) (n : ℕ),
      0≤S → 0≤D → 0≤T 0 → lam^n*S≤η → T 0≤D →
      (∀ k<n, T (k+1)≤lam*T k+K*(lam^k*S)*T k) →
      (∀ k<n, ‖y (k+1)-A (y k)‖≤K*(lam^k*S)*T k) →
      ∀ k≤n, ‖y k-(A^[k]) (y 0)‖≤
        (P*(2*K*S*D)/(lam*(lam-1)))*(lam^k)^2 := by
  obtain ⟨η,hη,hEnv⟩ := scaled_mixed_prefix hLam hK
  refine ⟨η,hη,?_⟩
  intro T y S D n hS hD _ hScale h0 hStep hDef
  have hB := hEnv T S D n hS hD hScale h0 hStep
  have hK2 : 0≤2*K*S*D := by positivity
  have hP' := iterate_error_of_geometric_forcing A hLam hP₀ hP hK2 zero_le_one y n
    (fun k hk => (hDef k hk).trans ((mul_le_mul_of_nonneg_left (hB k hk.le)
      (by have hlam := zero_lt_one.trans hLam; positivity)).trans_eq (by ring)))
  intro k hk
  simpa only [mul_one] using hP' k hk

#print axioms scaled_mixed_prefix
#print axioms iterate_mixed_secant_error

end
end FeigenbaumTangency
