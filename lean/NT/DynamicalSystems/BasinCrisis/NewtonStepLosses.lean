import NT.DynamicalSystems.BasinCrisis.NewtonMesh

namespace BasinCrisis

noncomputable section

/-- Evenly spaced inner work strips. Index zero is the outer strip,
and index `m` is the next outer strip in the Newton mesh. -/
def newtonWorkWidth (s w : ℝ) (n m i : ℕ) : ℝ :=
  newtonMeshWidth s w n - ((i:ℝ)/m)*(newtonMeshWidth s w n-newtonMeshWidth s w (n+1))

theorem newtonWorkWidth_outer (s w : ℝ) (n m : ℕ) :
    newtonWorkWidth s w n m 0 = newtonMeshWidth s w n := by simp [newtonWorkWidth]

theorem newtonWorkWidth_inner (s w : ℝ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    newtonWorkWidth s w n m m = newtonMeshWidth s w (n+1) := by
  unfold newtonWorkWidth
  rw [div_self (by exact_mod_cast hm.ne'),one_mul]
  ring

theorem newtonWorkWidth_gap (s w : ℝ) (n i m : ℕ) :
    newtonWorkWidth s w n m i-newtonWorkWidth s w n m (i+1) =
      ((w/2)/(m:ℝ))*(1/2:ℝ)^n := by
  unfold newtonWorkWidth
  rw [newtonMesh_gap,Nat.cast_add,Nat.cast_one,add_div]
  rw [div_eq_mul_inv, div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem newtonWorkWidth_above_fixed {s w : ℝ} (hw : 0 < w)
    {m i n : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    s < newtonWorkWidth s w n m i := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hx : (i:ℝ)/(m:ℝ) ≤ 1 := (div_le_one hm₀).2 (by exact_mod_cast hi)
  have hgap := newtonMesh_gap_pos s hw n
  have h := mul_le_mul_of_nonneg_right hx hgap.le
  unfold newtonWorkWidth
  linarith [newtonMesh_lower s hw (n+1)]

/-- The fixed pivot strips can be chosen once below the positive
limiting width. They are not part of the successive work mesh. -/
theorem fixed_pivot_widths_below_work {s w : ℝ} (hs : 0 < s) (hw : 0 < w)
    {m i n : ℕ} (hm : 0 < m) (hi : i ≤ m) :
    0 < s/4 ∧ s/4 < s/2 ∧ s/2 < 3*s/4 ∧
      3*s/4 < newtonWorkWidth s w n m i := by
  have hx := newtonWorkWidth_above_fixed (s:=s) (n:=n) hw hm hi
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem newtonWorkWidth_gap_loss (s w : ℝ) (n i m p : ℕ) :
    1/(newtonWorkWidth s w n m i-newtonWorkWidth s w n m (i+1))^p =
      (1/((w/2)/(m:ℝ))^p)*((2:ℝ)^p)^n := by
  rw [newtonWorkWidth_gap]
  have h := newtonMesh_loss (s:=s) (w:=(w/(m:ℝ))) n p
  rw [newtonMesh_gap] at h
  have he : (w/2)/(m:ℝ) = (w/(m:ℝ))/2 := by ring
  rwa [he]

/-- The polynomial correction and quadratic-error losses fit one
exponential mesh budget. Extra nonnegative constants can be folded
into the prefactors without changing the base of the mesh. -/
theorem newtonMesh_common_loss {K₀ a : ℝ} (hK₀ : 0 ≤ K₀) (ha : 1 ≤ a)
    (n p q : ℕ) :
    (K₀*a^n)^p = K₀^p*(a^p)^n ∧
      (K₀*a^n)^p ≤ K₀^p*(a^(max p q))^n ∧
      (K₀*a^n)^q ≤ K₀^q*(a^(max p q))^n := by
  have he (k : ℕ) : (K₀*a^n)^k = K₀^k*(a^k)^n := by
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n k]
  have hl (k : ℕ) (hk : k ≤ max p q) :
      (K₀*a^n)^k ≤ K₀^k*(a^(max p q))^n := by
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans ha) _) (pow_le_pow_right₀ ha hk) _) (pow_nonneg hK₀ _)
  exact ⟨he p,hl p (le_max_left _ _),hl q (le_max_right _ _)⟩

#print axioms newtonWorkWidth_gap
#print axioms fixed_pivot_widths_below_work
#print axioms newtonWorkWidth_gap_loss
#print axioms newtonMesh_common_loss

end
end BasinCrisis
