import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

def initialTwistWindow : Set ℝ := Icc (1/8) (3/8)

def initialBandRadius (b : ℝ) : ℝ := Real.arcsin (3/b)/Real.pi

/-- The two sine levels corresponding to the two resonances on the
specified lift of the twist window. -/
def initialLevel (positive : Bool) (τ : ℝ) : ℝ :=
  (if positive = true then (1/2:ℝ) else -1/2)-τ

theorem initialBandRadius_pos_le {b : ℝ} (hb : 24 ≤ b) :
    0 < initialBandRadius b ∧ initialBandRadius b ≤ 1/16 := by
  have hb' : 0 < b := by linarith
  have ht : 3/b ≤ (1/8:ℝ) := (div_le_iff₀ hb').mpr (by nlinarith)
  have hfield : 2/Real.pi * |Real.pi/16| = (1/8:ℝ) := by
    rw [abs_of_pos (by positivity : 0 < Real.pi/16)]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hsin : (1/8:ℝ) ≤ Real.sin (Real.pi/16) := by
    have hangle : |Real.pi/16| ≤ Real.pi/2 := by
      rw [abs_of_pos (by positivity : 0 < Real.pi/16)]
      linarith [Real.pi_pos]
    have h := Real.mul_abs_le_abs_sin hangle
    have hnon : 0 ≤ Real.sin (Real.pi/16) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    rwa [hfield,abs_of_nonneg hnon] at h
  have hangle : Real.pi/16 ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hpos : 0 < 3/b := by positivity
  have hsmall : 3/b∈Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hle := (Real.arcsin_le_iff_le_sin hsmall hangle).mpr (ht.trans hsin)
  exact ⟨div_pos (Real.arcsin_pos.mpr (by positivity)) Real.pi_pos,
    (div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩

theorem abs_sin_half_lt_iff {b x : ℝ} (hb : 24 ≤ b)
    (hx : x∈Icc (-1/2:ℝ) (1/2)) :
    |Real.sin (Real.pi*x)| < 3/b ↔ |x| < initialBandRadius b := by
  have hb' : 0 < b := by linarith
  have ht : 0 < 3/b := by positivity
  have ht₁ : 3/b ≤ 1 := (div_le_iff₀ hb').mpr (by nlinarith)
  let a := Real.arcsin (3/b)
  have ha : a∈Icc (-(Real.pi/2)) (Real.pi/2) := Real.arcsin_mem_Icc _
  have han : -a∈Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [ha.2],by linarith [ha.1]⟩
  have hy : Real.pi*x∈Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le]⟩
  have hp : Real.sin a=3/b := Real.sin_arcsin (by linarith) ht₁
  have hm : Real.sin (-a)= -(3/b) := by rw [Real.sin_neg,hp]
  calc
    _ ↔ Real.sin (-a) < Real.sin (Real.pi*x) ∧ Real.sin (Real.pi*x) < Real.sin a := by
      rw [abs_lt,hm,hp]
    _ ↔ -a < Real.pi*x ∧ Real.pi*x < a :=
      and_congr (Real.strictMonoOn_sin.lt_iff_lt han hy) (Real.strictMonoOn_sin.lt_iff_lt hy ha)
    _ ↔ _ := by
      rw [← abs_lt,abs_mul,abs_of_pos Real.pi_pos,initialBandRadius,lt_div_iff₀ Real.pi_pos,
        mul_comm Real.pi]

/-- On the fixed window [1/8,3/8], the initial critical phases are
exactly the two indicated open bands in the real sine value. There is
no third resonance in the range of the actual forcing. -/
theorem firstCritical_iff_levels (b τ : ℝ) (hb : 24 ≤ b) (hτ : τ∈initialTwistWindow)
    (θ : UnitAddCircle) :
    θ∈firstCritical b τ ↔ ∃ positive : Bool,
      |BaseSine.sine θ-initialLevel positive τ| < initialBandRadius b := by
  let w := BaseSine.sine θ+τ
  let d := initialBandRadius b
  have hd : d ≤ 1/16 := (initialBandRadius_pos_le hb).2
  have hsin := abs_le.mp (BaseSine.sine_bounded θ)
  have hw₀ : -7/8 ≤ w := by linarith [hsin.1,hτ.1]
  have hw₁ : w ≤ 11/8 := by linarith [hsin.2,hτ.2]
  change |Real.cos (Real.pi*w)| < 3/b ↔ ∃ q : Bool,
    |BaseSine.sine θ-initialLevel q τ| < d
  have hleft : BaseSine.sine θ-initialLevel false τ=w+1/2 := by simp [initialLevel,w]; ring
  have hright : BaseSine.sine θ-initialLevel true τ=w-1/2 := by simp [initialLevel,w]; ring
  have hleftTr : Real.sin (Real.pi*(w+1/2))=Real.cos (Real.pi*w) := by
    rw [show Real.pi*(w+1/2)=Real.pi*w+Real.pi/2 by ring,Real.sin_add_pi_div_two]
  have hrightTr : Real.sin (Real.pi*(w-1/2))= -Real.cos (Real.pi*w) := by
    rw [show Real.pi*(w-1/2)=Real.pi*w-Real.pi/2 by ring,Real.sin_sub_pi_div_two]
  by_cases h₀ : w ≤ 0
  · have hw : w+1/2∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith,by linarith⟩
    rw [← hleftTr,abs_sin_half_lt_iff hb hw]
    constructor
    · exact fun h => ⟨false,hleft.symm ▸ h⟩
    · rintro ⟨q,h⟩
      cases q
      · rwa [hleft] at h
      · rw [hright,abs_lt] at h
        linarith [h.1]
  by_cases h₁ : w ≤ 1
  · have hw : w-1/2∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith,by linarith⟩
    rw [← abs_neg (Real.cos (Real.pi*w)),← hrightTr,abs_sin_half_lt_iff hb hw]
    constructor
    · exact fun h => ⟨true,hright.symm ▸ h⟩
    · rintro ⟨q,h⟩
      cases q
      · rw [hleft,abs_lt] at h
        linarith [h.2]
      · rwa [hright] at h
  have hw : w-3/2∈Icc (-1/2:ℝ) (1/2) := ⟨by linarith,by linarith⟩
  have htr : Real.sin (Real.pi*(w-3/2))=Real.cos (Real.pi*w) := by
    rw [show Real.pi*(w-3/2)=Real.pi*(w-1/2)-Real.pi by ring,Real.sin_sub_pi,hrightTr,neg_neg]
  rw [← htr,abs_sin_half_lt_iff hb hw]
  constructor
  · intro h
    rw [abs_lt] at h
    linarith [h.1]
  · rintro ⟨q,h⟩
    cases q
    · rw [hleft,abs_lt] at h
      linarith [h.2]
    · rw [hright,abs_lt] at h
      linarith [h.2]

#print axioms initialBandRadius_pos_le
#print axioms firstCritical_iff_levels

end
end AutonomousStrange.BaseProjective
