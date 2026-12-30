import Witness.AnalyticQuadraticConjugacy

namespace FeigenbaumTangency

open Set Filter Function
open scoped Topology
noncomputable section

/-- Iterating the fixed-point identity produces the exact
scaled return equation on the invariant interval. -/
theorem scaled_return_identity {α : Type*} {F S : α → α} {I : Set α}
    (hF : MapsTo F I I) (hS : MapsTo S I I)
    (hEq : ∀ x∈I, F (F (S x))=S (F x)) :
    ∀ n : ℕ, ∀ x∈I, (F^[2^n]) ((S^[n]) x)=(S^[n]) (F x) := by
  intro n
  induction n with
  | zero => intro x hx; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ,show 2^n*2=2^n+2^n by omega,iterate_add_apply,
      iterate_succ_apply (f:=S),ih _ (hS hx),ih _ (hF (hS hx)),hEq x hx]
    rfl

/-- The scaling branch preserves the physical interval and
its range is separated from the positive inverse branch. -/
theorem scale_branch_maps {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    MapsTo (fun x => -a*x) (Icc (-a) 1) (Icc (-a) (a^2)) ∧
      Icc (-a) (a^2) ⊆ Icc (-a) 1 := by
  refine ⟨?_,fun _ hx => ⟨hx.1,hx.2.trans (by nlinarith only [mul_pos ha (sub_pos.mpr ha₁),ha₁])⟩⟩
  intro x hx
  exact ⟨by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hx.2)],
    by nlinarith only [mul_nonneg ha.le (show 0 ≤ x+a by linarith only [hx.1])]⟩

/-- The actual tip has the exact signed dyadic values;
it cannot be periodic since those values are all distinct. -/
theorem critical_dyadic_orbit_of_fixed_equation
    {F : ℝ → ℝ} {a : ℝ} (ha : 0<a) (ha₁ : a<1)
    (hF : MapsTo F (Icc (-a) 1) (Icc (-a) 1)) (h0 : F 0=1)
    (hEq : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) :
    (∀ n : ℕ, (F^[2^n]) 0=(-a)^n) ∧
      ∀ d>0, ¬ IsPeriodicPt F d 0 := by
  let S := fun x : ℝ => -a*x
  have hS : MapsTo S (Icc (-a) 1) (Icc (-a) 1) :=
    (scale_branch_maps ha ha₁).1.mono_right (scale_branch_maps ha ha₁).2
  have hPow (n : ℕ) (x : ℝ) : (S^[n]) x=(-a)^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,pow_succ]
      dsimp [S]
      ring
  have hDy (n : ℕ) : (F^[2^n]) 0=(-a)^n := by
    have h := scaled_return_identity hF hS hEq n 0 ⟨neg_nonpos.mpr ha.le,zero_le_one⟩
    simpa only [h0,hPow,mul_zero,mul_one] using h
  refine ⟨hDy,fun d hd hPer => ?_⟩
  have hInj : Injective (fun n : ℕ => (F^[2^n]) 0) := by
    intro i j hij
    change (F^[2^i]) 0=(F^[2^j]) 0 at hij
    rw [hDy,hDy] at hij
    have hh := congrArg abs hij
    simp only [abs_pow,abs_neg,abs_of_pos ha] at hh
    exact (pow_right_strictAnti₀ ha ha₁).injective hh
  let f (n : ℕ) : Fin d := ⟨2^n % d,Nat.mod_lt _ hd⟩
  have hfin : Injective f := by
    intro i j he
    have hh : 2^i % d = 2^j % d := congrArg Fin.val he
    apply hInj
    change (F^[2^i]) 0=(F^[2^j]) 0
    rw [←hPer.iterate_mod_apply (2^i),←hPer.iterate_mod_apply (2^j),hh]
  letI : Finite ℕ := Finite.of_injective f hfin
  exact not_finite ℕ

/-- The two symbolic branch transitions forced by the real
fixed-point equation, including their separated ranges. -/
theorem TangencyRightBranch.symbolic_branches_of_fixed_equation
    {F ψ W U : ℝ → ℝ} {a : ℝ} (R : TangencyRightBranch F ψ a)
    (C : SquarePushforwardChart F ψ W U (-a) 1) (hFa : a < F a)
    (hEq : ∀ x∈Icc (-a) 1, F (F (-a*x))= -a*F x) :
    let I := Icc (-a) 1
    let S := fun x : ℝ => -a*x
    let V := ψ ∘ S
    MapsTo S I (Icc (-a) (a^2)) ∧ MapsTo V I (Icc (F a) 1) ∧
      EqOn (F ∘ V) S I ∧ EqOn (F ∘ S) (V ∘ F) I := by
  let I := Icc (-a) 1
  let S := fun x : ℝ => -a*x
  let V := ψ ∘ S
  have hSa := (scale_branch_maps R.scale_pos R.scale_lt_one).1
  have hS : MapsTo S I I := hSa.mono_right (scale_branch_maps R.scale_pos R.scale_lt_one).2
  have hI : I ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    exact ⟨by linarith only [R.scale_lt_one,hx.1],hx.2⟩
  have hF : MapsTo F I I := C.old_mapsTo.mono_left hI
  have hFVa (x : ℝ) (hx : x∈I) : F (V x)=S x := (R.inverse_data _ (hS hx)).2
  have hV0 (x : ℝ) (hx : x∈I) : V x∈Icc (0:ℝ) 1 := (R.inverse_data _ (hS hx)).1
  have hFV (x : ℝ) (hx : x∈I) : F (S x)=V (F x) := by
    have hAbs : |S x|≤a := by
      have hh := hI hx
      dsimp [S]
      rw [abs_mul,abs_neg,abs_of_pos R.scale_pos]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hh) R.scale_pos.le).trans_eq (mul_one a)
    have hABS : |S x|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,hAbs.trans R.scale_lt_one.le⟩
    have haI : a∈Icc (0:ℝ) 1 := ⟨R.scale_pos.le,R.scale_lt_one.le⟩
    have hFAbs : F |S x|=F (S x) := by
      by_cases hz : 0≤S x
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg (lt_of_not_ge hz),C.evenF]
    have hLo := R.decreasing.antitoneOn hABS haI hAbs
    rw [hFAbs] at hLo
    have hL : F (S x)∈Icc (0:ℝ) 1 :=
      ⟨(R.scale_pos.trans (hFa.trans_le hLo)).le,(hF (hS hx)).2⟩
    apply R.decreasing.injOn hL (hV0 _ (hF hx))
    exact (hEq x hx).trans (hFVa _ (hF hx)).symm
  have hFx : F a∈Icc (0:ℝ) 1 :=
    ⟨(R.scale_pos.trans hFa).le,(C.old_mapsTo (show a∈Icc (-1:ℝ) 1 from
      ⟨by linarith only [R.scale_pos],R.scale_lt_one.le⟩)).2⟩
  have hFFa : F (F a)=a^2 := by
    have hh := hEq 1 (show (1:ℝ)∈I from ⟨by linarith only [R.scale_pos],le_rfl⟩)
    rw [mul_one,C.evenF,R.right_endpoint] at hh
    nlinarith only [hh]
  refine ⟨hSa,fun x hx => ⟨?_,(hV0 x hx).2⟩,fun x hx => hFVa x hx,fun x hx => hFV x hx⟩
  change F a ≤ V x
  by_contra! hn
  have hh := R.decreasing (hV0 x hx) hFx hn
  rw [hFVa _ hx,hFFa] at hh
  exact (not_lt_of_ge (hSa hx).2) hh

#print axioms scaled_return_identity
#print axioms critical_dyadic_orbit_of_fixed_equation
#print axioms TangencyRightBranch.symbolic_branches_of_fixed_equation

end
end FeigenbaumTangency
