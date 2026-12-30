import Witness.LanfordRealReturn

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The scale of the nth doubled return is the original
critical orbit value, rather than a separately chosen factor. -/
def realReturnScale (G : ℝ→ℝ) (n : ℕ) : ℝ := (G^[2^n]) 0

theorem realReturnScale_succ (G : ℝ→ℝ) (n : ℕ) :
    realReturnScale G (n+1)=(G^[2^n]) (realReturnScale G n) := by
  unfold realReturnScale
  rw [pow_succ,mul_two,Function.iterate_add_apply]

theorem realReturnScale_earlier_ne_zero {G : ℝ→ℝ} {n j : ℕ}
    (hj : j≤n) (hn : realReturnScale G n≠0) : realReturnScale G j≠0 := by
  intro hj0
  have hf : IsFixedPt (G^[2^j]) (0:ℝ) := hj0
  have hEq : (2:ℕ)^n=2^j*2^(n-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
  apply hn
  unfold realReturnScale
  rw [hEq,Function.iterate_mul]
  exact hf.iterate _

private theorem normalizedRealReturn_scaled_double (F : ℝ→ℝ) {s : ℝ} (hs : s≠0)
    (x : ℝ) :
    normalizedRealReturn (fun y => F (s*y)/s) x=F (F (F s*x))/F s := by
  unfold normalizedRealReturn
  dsimp only
  rw [mul_one]
  have he₁ : s*(F s/s*x)=F s*x := by field_simp
  rw [he₁]
  have he₂ : s*(F (F s*x)/s)=F (F s*x) := by field_simp
  rw [he₂,div_div_eq_mul_div]
  field_simp

theorem normalizedRealReturn_iterate_scale {G : ℝ→ℝ} (hG : G 0=1) {n : ℕ}
    (hn : realReturnScale G n≠0) :
    (normalizedRealReturn^[n]) G =
      fun x => (G^[2^n]) (realReturnScale G n*x)/realReturnScale G n := by
  induction n with
  | zero =>
    funext x
    simp only [Function.iterate_zero_apply,pow_zero,Function.iterate_one,realReturnScale,hG,one_mul,div_one]
  | succ n ih =>
    have h0 := realReturnScale_earlier_ne_zero (Nat.le_succ n) hn
    rw [Function.iterate_succ_apply',ih h0]
    funext x
    rw [normalizedRealReturn_scaled_double _ h0,realReturnScale_succ,pow_succ,mul_two,
      Function.iterate_add_apply]

theorem scaled_point_iterate (s : ℝ) (n : ℕ) (x : ℝ) :
    ((fun y : ℝ => s*y)^[n]) x=s^n*x := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]; ring

theorem normalizedRealReturn_even {F : ℝ→ℝ} (hF : Function.Even F) :
    Function.Even (normalizedRealReturn F) := by
  intro x
  unfold normalizedRealReturn
  rw [mul_neg,hF]

theorem normalizedRealReturn_iterate_even {F : ℝ→ℝ} (hF : Function.Even F) (n : ℕ) :
    Function.Even ((normalizedRealReturn^[n]) F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [Function.iterate_succ_apply']; exact normalizedRealReturn_even ih

/-- Once a doubled first return agrees on the old cycling
interval, all intermediate critical scales are nonzero and
the actual normalized iterate agrees on the full symmetric
interval. The reflection uses evenness of the maps. -/
theorem normalizedRealReturn_of_deep_eqOn {F G : ℝ→ℝ} {a : ℝ} (ha : 0<a)
    (hF0 : F 0=1) (hG0 : G 0=1) (hFe : Function.Even F) (hGe : Function.Even G)
    {n : ℕ} (h : let S := fun x : ℝ => -a*x
      EqOn (((G^[2^n]) ∘ (S^[n]))) ((S^[n]) ∘ F) (Icc (-a) 1)) :
    EqOn ((normalizedRealReturn^[n]) G) F (Icc (-1) 1) := by
  let S := fun x : ℝ => -a*x
  have hσ : realReturnScale G n=(-a)^n := by
    have h0 := h (show (0:ℝ) ∈ Icc (-a) 1 from ⟨by linarith only [ha],by norm_num⟩)
    change (G^[2^n]) ((S^[n]) 0)=(S^[n]) (F 0) at h0
    rw [scaled_point_iterate,scaled_point_iterate,hF0,mul_zero,mul_one] at h0
    exact h0
  have hσ0 : realReturnScale G n≠0 := by
    rw [hσ]
    exact pow_ne_zero n (neg_ne_zero.mpr ha.ne')
  have hSmall : EqOn ((normalizedRealReturn^[n]) G) F (Icc (-a) 1) := by
    intro x hx
    have h1 := h hx
    change (G^[2^n]) ((S^[n]) x)=(S^[n]) (F x) at h1
    rw [scaled_point_iterate,scaled_point_iterate,←hσ] at h1
    rw [normalizedRealReturn_iterate_scale hG0 hσ0]
    change (G^[2^n]) (realReturnScale G n*x)/realReturnScale G n=F x
    rw [h1]
    field_simp
  intro x hx
  by_cases hx0 : 0≤x
  · exact hSmall ⟨by linarith only [ha,hx0],hx.2⟩
  · have hx' : -x∈Icc (-a) 1 := ⟨by linarith only [ha,lt_of_not_ge hx0],
      by linarith only [hx.1]⟩
    have he := hSmall hx'
    rwa [normalizedRealReturn_iterate_even hGe n x,hFe x] at he

theorem normalizedRealReturn_eqOn_preserved {F G : ℝ→ℝ} {I : Set ℝ} (h1 : (1:ℝ)∈I)
    (hu : MapsTo (fun x => F 1*x) I I) (hMap : MapsTo F I I) (hEq : EqOn G F I) :
    EqOn (normalizedRealReturn G) (normalizedRealReturn F) I := by
  intro x hx
  unfold normalizedRealReturn
  rw [hEq h1,hEq (hu hx),hEq (hMap (hu hx))]

/-- The compactly supported smooth test leaves every
sufficiently deep normalized return unchanged, with no
further dynamical hypothesis about those returns. -/
theorem TangencyRightBranch.bump_normalized_returns_eq
    {F ψ W U : ℝ→ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1)
    (hFa : a<F a) (hFixed : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x)
    {k : ℝ→ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hK : realFeigenbaumCantor F a ⊆ O) (hOne : (1:ℝ)∈realFeigenbaumCantor F a) (hk : EqOn k 0 O) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      EqOn ((normalizedRealReturn^[n]) (fun x => F x+t*k (F x))) F (Icc (-1) 1) := by
  filter_upwards [R.real_cantor_postcomposition_same_deep_returns C hFa hFixed hO hK hk] with n hn
  intro t
  have h0 : (fun x => F x+t*k (F x)) 0=1 := by
    change F 0+t*k (F 0)=1
    rw [R.critical_value,hk (hK hOne)]
    simp
  have hE : Function.Even (fun x => F x+t*k (F x)) := by
    intro x
    change F (-x)+t*k (F (-x))=F x+t*k (F x)
    rw [C.evenF]
  exact normalizedRealReturn_of_deep_eqOn R.scale_pos R.critical_value h0 C.evenF hE (hn t)

#print axioms normalizedRealReturn_iterate_scale
#print axioms normalizedRealReturn_of_deep_eqOn
#print axioms TangencyRightBranch.bump_normalized_returns_eq

end
end FeigenbaumTangency
