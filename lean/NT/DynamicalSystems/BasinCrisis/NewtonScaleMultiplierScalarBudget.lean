import NT.DynamicalSystems.BasinCrisis.NewtonScaleNormalPairRestriction

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem absorb_small {L v c : ℝ} (hL : 1 ≤ L) (hv : 0 ≤ v) (hc : c ≤ L) {n : ℕ} :
    c*(L^n*v) ≤ L^(n+1)*v := by
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (pow_nonneg (by linarith : 0 ≤ L) n) hv)).trans_eq
    (by rw [pow_succ]; ring)

private theorem widen_small {L v : ℝ} (hL : 1 ≤ L) (hv : 0 ≤ v) {n m : ℕ} (h : n ≤ m) :
    L^n*v ≤ L^m*v :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL h) hv

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 3000 in
/-- A common coarse budget for the exact multiplier formulas. The
large constant is harmless for a superexponentially shrinking mesh:
the small error factor is never discarded in the final residual. -/
theorem scale_multiplier_scalar_caps
    {L e d g V a b a₀ b₀ B₁ B₂ S : ℝ}
    (hL : 1024 ≤ L) (he : 0 ≤ e) (he₁ : e ≤ 1) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hed : e*d ≤ g) (hV₀ : 0 ≤ V) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha₀' : 0 ≤ a₀) (hb₀' : 0 ≤ b₀) (hB₁₀ : 0 ≤ B₁) (hB₂₀ : 0 ≤ B₂) (hS₀ : 0 ≤ S)
    (hV : V ≤ L*(d+g)) (ha : a ≤ L*e) (hb : b ≤ L*g)
    (ha' : a₀ ≤ L*e^2) (hb' : b₀ ≤ L*(e*g))
    (hB₁ : B₁ ≤ L*d) (hB₂ : B₂ ≤ L*d) (hS : S ≤ L*d) :
    let C := 8*b+132*a*V+4*a*B₁
    let Z := 12*a*C+20*a*b+336*a^2*V+5*a^2*B₂
    let Q := 8*b₀+64*a₀*(V+S+B₂)
    (3*b+22*a*V+a*B₂ ≤ L^3*g) ∧
      ((a*C+2*a*b+Z/8+5*a^2*V)+(2*Q+(10/3)*V*a₀) ≤ L^6*(e*g)) ∧
      (3*a^2+4*a₀ ≤ L^3*e^2) := by
  intro C Z Q
  let v := e*g
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hv : 0 ≤ v := mul_nonneg he hg
  have heG : e*g ≤ g := by simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁ hg
  have hEv : e*(d+g) ≤ 2*g := by rw [mul_add]; linarith
  have hEv2 : e^2*(d+g) ≤ 2*v := by
    rw [show e^2*(d+g) = e*(e*(d+g)) by ring,show 2*v=e*(2*g) by unfold v; ring]
    exact mul_le_mul_of_nonneg_left hEv he
  have hLmE : 0 ≤ L*e := mul_nonneg hL₀ he
  have hLmV : 0 ≤ L*v := mul_nonneg hL₀ hv
  have hav : a*V ≤ 2*(L^2*g) := by
    calc
      _ ≤ (L*e)*(L*(d+g)) := mul_le_mul ha hV hV₀ hLmE
      _ = L^2*(e*(d+g)) := by ring
      _ ≤ L^2*(2*g) := mul_le_mul_of_nonneg_left hEv (sq_nonneg _)
      _ = _ := by ring
  have haB {B : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ L*d) : a*B ≤ L^2*g := by
    calc
      _ ≤ (L*e)*(L*d) := mul_le_mul ha hB hB₀ hLmE
      _ = L^2*(e*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hed (sq_nonneg _)
  have hBg := hb.trans (by simpa only [pow_one] using widen_small hL₁ hg (show 1 ≤ 2 by decide))
  have hC : C ≤ L^3*g := by
    refine (show C ≤ 276*(L^2*g) by dsimp only [C]; linarith only [hBg,hav,haB hB₁₀ hB₁]).trans ?_
    exact absorb_small hL₁ hg (by linarith) (n:=2)
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have haC : a*C ≤ L^4*v := (mul_le_mul ha hC hC₀ hLmE).trans_eq (by unfold v; ring)
  have hab : a*b ≤ L^2*v := (mul_le_mul ha hb hb₀ hLmE).trans_eq (by unfold v; ring)
  have ha₂ := pow_le_pow_left₀ ha₀ ha 2
  have ha₂V : a^2*V ≤ 2*(L^3*v) := by
    calc
      _ ≤ (L*e)^2*(L*(d+g)) := mul_le_mul ha₂ hV hV₀ (sq_nonneg _)
      _ = L^3*(e^2*(d+g)) := by ring
      _ ≤ L^3*(2*v) := mul_le_mul_of_nonneg_left hEv2 (pow_nonneg hL₀ _)
      _ = _ := by ring
  have ha₂B : a^2*B₂ ≤ L^3*v := by
    calc
      _ ≤ (L*e)^2*(L*d) := mul_le_mul ha₂ hB₂ hB₂₀ (sq_nonneg _)
      _ = L^3*(e*(e*d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hed he) (pow_nonneg hL₀ _)
  have hZ : Z ≤ L^5*v := by
    have hv24 := widen_small hL₁ hv (show 2 ≤ 4 by decide)
    have hv34 := widen_small hL₁ hv (show 3 ≤ 4 by decide)
    have hz : Z ≤ 709*(L^4*v) := by dsimp only [Z]; linarith only [haC,hab,ha₂V,ha₂B,hv24,hv34]
    exact hz.trans (absorb_small hL₁ hv (by linarith) (n:=4))
  have hVa₀ : V*a₀ ≤ 2*(L^2*v) := by
    calc
      _ ≤ (L*(d+g))*(L*e^2) := mul_le_mul hV ha' ha₀' (mul_nonneg hL₀ (add_nonneg hd hg))
      _ = L^2*(e^2*(d+g)) := by ring
      _ ≤ L^2*(2*v) := mul_le_mul_of_nonneg_left hEv2 (sq_nonneg _)
      _ = _ := by ring
  have ha₀B {B : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ L*d) : a₀*B ≤ L^2*v := by
    calc
      _ ≤ (L*e^2)*(L*d) := mul_le_mul ha' hB hB₀ (mul_nonneg hL₀ (sq_nonneg _))
      _ = L^2*(e*(e*d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hed he) (sq_nonneg _)
  have hQ : Q ≤ L^3*v := by
    have hbb := hb'.trans (by simpa only [pow_one] using widen_small hL₁ hv (show 1 ≤ 2 by decide))
    have q : Q ≤ 264*(L^2*v) := by
      dsimp only [Q]
      linarith only [hbb,hVa₀,ha₀B hS₀ hS,ha₀B hB₂₀ hB₂,
        show a₀*(V+S+B₂)=V*a₀+a₀*S+a₀*B₂ by ring]
    exact q.trans (absorb_small hL₁ hv (by linarith) (n:=2))
  refine ⟨?_,?_,?_⟩
  · exact (show 3*b+22*a*V+a*B₂ ≤ 48*(L^2*g) by linarith only [hBg,hav,haB hB₂₀ hB₂]).trans
      (absorb_small hL₁ hg (by linarith) (n:=2))
  · have h25 := widen_small hL₁ hv (show 2 ≤ 5 by decide)
    have h35 := widen_small hL₁ hv (show 3 ≤ 5 by decide)
    have h45 := widen_small hL₁ hv (show 4 ≤ 5 by decide)
    have h5 : 0 ≤ L^5*v := mul_nonneg (pow_nonneg hL₀ _) hv
    exact (show (a*C+2*a*b+Z/8+5*a^2*V)+(2*Q+(10/3)*V*a₀) ≤ 24*(L^5*v) by
      linarith only [haC,hab,hZ,ha₂V,hQ,hVa₀,h25,h35,h45,h5]).trans
      (absorb_small hL₁ hv (by linarith) (n:=5))
  · have h : a^2 ≤ L^2*e^2 := ha₂.trans_eq (by ring)
    have h' := ha'.trans (by simpa only [pow_one] using widen_small hL₁ (sq_nonneg e) (show 1 ≤ 2 by decide))
    exact (show 3*a^2+4*a₀ ≤ 7*(L^2*e^2) by linarith only [h,h']).trans
      (absorb_small hL₁ (sq_nonneg e) (by linarith) (n:=2))

#print axioms scale_multiplier_scalar_caps

end
end CoupledNewtonData
end BasinCrisis
