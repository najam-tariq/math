import Mathlib

namespace TSStack
noncomputable section

/-- A constant first difference of a real observable along a closed
shift cycle vanishes. This is the finite telescoping argument behind
the horizontal bar equations. -/
theorem first_difference_zero_on_period {G : Type*} [AddCommGroup G]
    (b : G→ℝ) (p : G) {n : ℕ} (hn : 0<n) (hp : n • p=0)
    (h : ∀ x, b ((x+p)+p)-b (x+p)=b (x+p)-b x) :
    ∀ x, b (x+p)=b x := by
  intro x
  let d (y : G) := b (y+p)-b y
  have hd (k : ℕ) : d (x+k • p)=d x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc]
      have hh : d ((x+k • p)+p)=d (x+k • p) := h (x+k • p)
      rw [hh,ih]
  have hv (k : ℕ) : b (x+k • p)=b x+(k:ℝ)*d x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hD := hd k
      change b ((x+k • p)+p)-b (x+k • p)=d x at hD
      rw [succ_nsmul,← add_assoc,Nat.cast_succ]
      linarith only [hD,ih]
  have hr := hv n
  rw [hp,add_zero] at hr
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hz : (n:ℝ)*d x=0 := by linarith only [hr]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn')

/-- If the projections on two basis roots obey their axial bar
equations and the projection on their difference obeys its bar
equation, the second projection is constant along every period of
the first root. This avoids assuming a Fourier basis. -/
theorem mixed_bar_projection {G : Type*} [AddCommGroup G]
    (a b : G→ℝ) (p q : G) {n : ℕ} (hn : 0<n) (hp : n • p=0)
    (ha : ∀ x, a (x+p)=a x) (hb : ∀ x, b (x+q)=b x)
    (hc : ∀ x, a (x+(p-q))-b (x+(p-q))=a x-b x) :
    (∀ x, b (x+p)=b x) ∧ (∀ x, a (x+q)=a x) := by
  have hD (x : G) : b (x+p)-b x=a (x-q)-a x := by
    have h₁ : a (x+(p-q))=a (x-q) := by
      rw [show x+(p-q)=(x-q)+p by abel,ha]
    have h₂ : b (x+(p-q))=b (x+p) := by
      rw [← hb (x+(p-q)),show (x+(p-q))+q=x+p by abel]
    have hr := hc x
    rw [h₁,h₂] at hr
    linarith only [hr]
  have hV := first_difference_zero_on_period b p hn hp (fun x => by
    rw [hD (x+p),hD x,show (x+p)-q=(x-q)+p by abel,ha,ha])
  refine ⟨hV,fun x => ?_⟩
  have hh := hD (x+q)
  rw [hV,sub_self,add_sub_cancel_right] at hh
  exact (sub_eq_zero.mp hh.symm).symm

#print axioms mixed_bar_projection

end
end TSStack
