import NT.DynamicalSystems.InformationDimension.Rates

open Set Real

namespace FOY
noncomputable section

def firstExcluded (p a₀ : ℝ) : ℝ :=
  a₀*((-log p)-(-log (1-p)))/(-log (1-p))

def secondExcluded (p a₀ : ℝ) : ℝ := -(2*p-1)*a₀/(p*(2-p))

theorem b₀_pos (P : Params) : 0<P.b₀ := by
  unfold Params.b₀
  exact neg_pos.mpr (log_neg (sub_pos.mpr P.p_lt_one) (by linarith [P.p_pos]))

theorem first_eq (P : Params) : P.K=0 ↔ P.d=firstExcluded P.p P.a₀ := by
  have h := P.K_cross
  have hb := b₀_pos P
  have he : firstExcluded P.p P.a₀=P.a₀*(P.b₁-P.b₀)/P.b₀ := rfl
  rw [he,eq_div_iff hb.ne']
  constructor
  · intro hk
    rw [hk,mul_zero] at h
    nlinarith only [h]
  · intro hk
    have hzero : P.A*P.K=0 := by nlinarith only [h,hk]
    exact (mul_eq_zero.mp hzero).resolve_left P.A_pos.ne'

theorem second_eq (P : Params) : P.cubic=0 ↔ P.d=secondExcluded P.p P.a₀ := by
  have h := P.cubic_cross
  have hr : 0<P.p*(2-P.p) := mul_pos P.p_pos (by linarith [P.p_lt_one])
  rw [secondExcluded,eq_div_iff hr.ne']
  constructor
  · intro hz
    rw [hz,mul_zero] at h
    nlinarith only [h]
  · intro hz
    have he : (6*P.v^2*P.A^2)*P.cubic=0 := by nlinarith only [h,hz]
    exact (mul_eq_zero.mp he).resolve_left (by positivity [P.v_pos,P.A_pos])

theorem finite_exceptional_fiber (p a₀ : ℝ) :
    {a₁ : ℝ | ∃ P : Params, P.p=p ∧ P.a₀=a₀ ∧ P.a₁=a₁ ∧ (P.K=0 ∨ P.cubic=0)}.Finite := by
  apply ((Set.finite_singleton (a₀+secondExcluded p a₀)).insert (a₀+firstExcluded p a₀)).subset
  rintro x ⟨P,hp,h₀,h₁,h|h⟩
  · apply Or.inl
    have hh := (first_eq P).mp h
    unfold Params.d at hh
    rw [hp,h₀,h₁] at hh
    linarith only [hh]
  · apply Or.inr
    have hh := (second_eq P).mp h
    unfold Params.d at hh
    rw [hp,h₀,h₁] at hh
    change x=a₀+secondExcluded p a₀
    linarith only [hh]

#print axioms finite_exceptional_fiber

end
end FOY
