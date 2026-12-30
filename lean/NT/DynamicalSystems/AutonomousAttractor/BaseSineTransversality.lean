import NT.DynamicalSystems.AutonomousAttractor.SmoothResponseChoice

namespace AutonomousStrange

open Set Function
open scoped Topology
noncomputable section

namespace BaseSine

def sine : UnitAddCircle → ℝ := circleTest true
def cosine : UnitAddCircle → ℝ := circleTest false
def forcing (θ : UnitAddCircle) : UnitAddCircle := (sine θ:UnitAddCircle)
def slope (θ : UnitAddCircle) : ℝ := 2*Real.pi*cosine θ
def resonant (τ : UnitAddCircle) : Set UnitAddCircle :=
  {θ | forcing θ + τ = ((1/2:ℝ):UnitAddCircle)}
def exceptional : Set UnitAddCircle := {0,((1/2:ℝ):UnitAddCircle)}

@[simp] theorem sine_coe (x : ℝ) : sine (x:UnitAddCircle)=Real.sin (2*Real.pi*x) := by simp [sine,circleTest_coe]

@[simp] theorem cosine_coe (x : ℝ) : cosine (x:UnitAddCircle)=Real.cos (2*Real.pi*x) := by simp [cosine,circleTest_coe]

theorem slope_is_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => sine (y:UnitAddCircle)) (slope (x:UnitAddCircle)) x := by
  have h : HasDerivAt (fun y : ℝ => 2*Real.pi*y) (2*Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2*Real.pi)
  simpa only [sine_coe,slope,cosine_coe,Function.comp_def,mul_comm (Real.cos (2*Real.pi*x))] using
    (Real.hasDerivAt_sin (2*Real.pi*x)).comp x h

theorem circle_pair_injective : Injective (fun θ => (sine θ,cosine θ)) := by
  intro a b h
  by_contra hne
  obtain ⟨s,hs⟩ := circleTest_separates hne
  cases s
  · exact hs (congrArg Prod.snd h)
  · exact hs (congrArg Prod.fst h)

theorem pythag (θ : UnitAddCircle) : sine θ^2+cosine θ^2=1 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [sine_coe,cosine_coe,Real.sin_sq_add_cos_sq]

theorem sine_bounded (θ : UnitAddCircle) : |sine θ|≤1 := circleTest_bounded true θ

theorem coe_int_circle (n : ℤ) : (((n:ℤ):ℝ):UnitAddCircle)=0 :=
  (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr ⟨n,by simp⟩

theorem exact_sine_finite (r : ℝ) : {θ | sine θ=r}.Finite := by
  by_cases h : {θ | sine θ=r}.Nonempty
  · obtain ⟨w,hw⟩ := h
    change sine w=r at hw
    let C : Set (ℝ × ℝ) := {(r,cosine w),(r,-cosine w)}
    have hC : C.Finite := (finite_singleton _).insert _
    refine hC.of_injOn (f := fun θ => (sine θ,cosine θ)) ?_ circle_pair_injective.injOn
    intro x hx
    change sine x=r at hx
    have he : cosine x^2=cosine w^2 := by
      have h1 := pythag x
      have h2 := pythag w
      rw [hx] at h1
      rw [hw] at h2
      linarith only [h1,h2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> simp [C,hx,h]
  · rw [not_nonempty_iff_eq_empty] at h
    rw [h]
    exact finite_empty

theorem resonant_finite (τ : UnitAddCircle) : (resonant τ).Finite := by
  by_cases h : (resonant τ).Nonempty
  · obtain ⟨w,hw⟩ := h
    change forcing w+τ=_ at hw
    let I : Set ℤ := Icc (-2) 2
    have hI : I.Finite := finite_Icc _ _
    refine (hI.biUnion (fun k _ => exact_sine_finite (sine w+(k:ℝ)))).subset ?_
    intro x hx
    change forcing x+τ=_ at hx
    have hEq : forcing x=forcing w := add_right_cancel (hx.trans hw.symm)
    have hz : ((sine x-sine w:ℝ):UnitAddCircle)=0 := by
      rw [AddCircle.coe_sub,show (sine x:UnitAddCircle)=forcing x from rfl,
        show (sine w:UnitAddCircle)=forcing w from rfl,hEq,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
    have hkR : (k:ℝ)=sine x-sine w := by simpa [zsmul_eq_mul] using hk
    have ⟨hx0,hx1⟩ := abs_le.mp (sine_bounded x)
    have ⟨hw0,hw1⟩ := abs_le.mp (sine_bounded w)
    have hLow : (-2:ℝ)≤k := by linarith only [hkR,hx0,hw1]
    have hHigh : (k:ℝ)≤2 := by linarith only [hkR,hx1,hw0]
    refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨⟨?_,?_⟩,?_⟩⟩
    · exact_mod_cast hLow
    · exact_mod_cast hHigh
    · change sine x=sine w+(k:ℝ)
      linarith only [hkR]
  · rw [not_nonempty_iff_eq_empty] at h
    rw [h]
    exact finite_empty

theorem exceptional_finite : exceptional.Finite := (finite_singleton _).insert _

theorem two_mul_half : (2:ℕ) • ((1/2:ℝ):UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (↑(2:ℕ):ℝ)*(1/2)=1 by norm_num]
  simpa using coe_int_circle 1

theorem exceptional_of_double_zero {τ : UnitAddCircle} (h : (2:ℕ) • τ=0) :
    τ ∈ exceptional := by
  let r := AddCircle.equivIco 1 0 τ
  have hr : (r.1:UnitAddCircle) = τ := (AddCircle.equivIco 1 0).symm_apply_apply τ
  have h2 : ((2*r.1:ℝ):UnitAddCircle)=0 := by
    rw [← show (2:ℕ) • r.1=2*r.1 by norm_num [nsmul_eq_mul],
      AddCircle.coe_nsmul,hr,h]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp h2
  have hkR : (k:ℝ)=2*r.1 := by simpa [zsmul_eq_mul] using hk
  have h0 : (0:ℝ)≤r.1 := r.2.1
  have h1 : r.1<(1:ℝ) := by simpa only [zero_add] using r.2.2
  have hk0 : (0:ℤ)≤k := by exact_mod_cast (show (0:ℝ)≤k by linarith only [hkR,h0])
  have hk2 : k<(2:ℤ) := by exact_mod_cast (show (k:ℝ)<2 by linarith only [hkR,h1])
  interval_cases k
  · have hR : r.1=0 := by norm_num at hkR; linarith only [hkR]
    rw [hR, AddCircle.coe_zero] at hr
    simp [exceptional,← hr]
  · have hR : r.1=1/2 := by norm_num at hkR; linarith only [hkR]
    rw [hR] at hr
    simp [exceptional,← hr]

/-- Jäger's distinct and nonzero derivative condition for the exact sine.
The only twists that need to be excluded are zero and one half. -/
theorem good_twist_transverse {τ : UnitAddCircle} (hτ : τ∉exceptional) :
    (∀ x∈resonant τ, slope x≠0) ∧ InjOn slope (resonant τ) := by
  constructor
  · intro x hx hs
    have hCos : cosine x=0 := (mul_eq_zero.mp hs).resolve_left (by positivity)
    have hsSq : sine x^2=1 := by simpa [hCos] using pythag x
    have he : forcing x=0 := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hsSq.trans (one_pow _).symm)) with h|h
      · rw [forcing,h]; simpa using coe_int_circle 1
      · rw [forcing,h]; simpa using coe_int_circle (-1)
    change forcing x+τ=_ at hx
    rw [he,zero_add] at hx
    exact hτ (by simp [exceptional,hx])
  · intro x hx y hy hs
    have hCos : cosine x=cosine y := mul_left_cancel₀ (by positivity : 2*Real.pi≠0) hs
    have he : sine x^2=sine y^2 := by
      have h1 := pythag x
      have h2 := pythag y
      rw [hCos] at h1
      linarith only [h1,h2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact circle_pair_injective (Prod.ext h hCos)
    · change forcing x+τ=_ at hx
      change forcing y+τ=_ at hy
      have hf : forcing x = -forcing y := by
        unfold forcing
        rw [h,AddCircle.coe_neg]
      have hz : (2:ℕ) • τ = 0 := by
        have hs := congrArg₂ (· + ·) hx hy
        change (forcing x+τ)+(forcing y+τ) = ((1/2:ℝ):UnitAddCircle)+((1/2:ℝ):UnitAddCircle) at hs
        rw [← two_nsmul,two_mul_half] at hs
        calc
          (2:ℕ) • τ = (forcing x+τ)+(forcing y+τ) := by rw [hf]; abel
          _ = 0 := hs
      exact (hτ (exceptional_of_double_zero hz)).elim

theorem sine_forcing_corollary_hypotheses :
    ∃ E : Set UnitAddCircle, E.Finite ∧
      ∀ τ∉E, (resonant τ).Finite ∧ (∀ x∈resonant τ, slope x≠0) ∧ InjOn slope (resonant τ) :=
  ⟨exceptional,exceptional_finite,fun τ hτ => ⟨resonant_finite τ,good_twist_transverse hτ⟩⟩

#print axioms slope_is_derivative
#print axioms resonant_finite
#print axioms sine_forcing_corollary_hypotheses

end BaseSine
end
end AutonomousStrange
