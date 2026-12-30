import Mathlib

namespace FeigenbaumTangency

open scoped BigOperators

/-- Fixed-point integer endpoints, used only for the
finite polynomial certificate. -/
abbrev LanfordInterval := ℤ × ℤ

def lanfordIntervalScale : ℤ := 1000000000000000

theorem lanfordIntervalScale_pos : 0<lanfordIntervalScale := by decide

namespace LanfordInterval

/-- Endpoints are stored in units of 1/scale. -/
def Encloses (I : LanfordInterval) (x : ℚ) : Prop :=
  (I.1:ℚ) ≤ (lanfordIntervalScale:ℚ)*x ∧ (lanfordIntervalScale:ℚ)*x ≤ (I.2:ℚ)

def embed (x : ℚ) : LanfordInterval :=
  (⌊(lanfordIntervalScale:ℚ)*x⌋,⌈(lanfordIntervalScale:ℚ)*x⌉)

theorem embed_sound (x : ℚ) : (embed x).Encloses x :=
  ⟨Int.floor_le _,Int.le_ceil _⟩

@[simp] theorem zero_sound : (0:LanfordInterval).Encloses 0 := by
  simp [Encloses]

theorem eq_zero_of_zero_interval {x : ℚ} (h : (0:LanfordInterval).Encloses x) : x=0 := by
  have h₀ : 0<(lanfordIntervalScale:ℚ) := by exact_mod_cast lanfordIntervalScale_pos
  have hh : (lanfordIntervalScale:ℚ)*x=0 := le_antisymm h.2 h.1
  exact (mul_eq_zero.mp hh).resolve_left h₀.ne'

theorem add_sound {I J : LanfordInterval} {x y : ℚ} (hx : I.Encloses x) (hy : J.Encloses y) :
    (I+J : LanfordInterval).Encloses (x+y) := by
  unfold Encloses at *
  change ((I.1+J.1:ℤ):ℚ) ≤ (lanfordIntervalScale:ℚ)*(x+y) ∧
    (lanfordIntervalScale:ℚ)*(x+y) ≤ ((I.2+J.2:ℤ):ℚ)
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

def neg (I : LanfordInterval) : LanfordInterval := (-I.2,-I.1)

theorem neg_sound {I : LanfordInterval} {x : ℚ} (hx : I.Encloses x) :
    (I.neg).Encloses (-x) := by
  unfold Encloses neg at *
  push_cast
  rw [mul_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private def lowerFour {α : Type*} [LinearOrder α] (a b c d : α) : α := min (min a b) (min c d)
private def upperFour {α : Type*} [LinearOrder α] (a b c d : α) : α := max (max a b) (max c d)

def rawMul (I J : LanfordInterval) : LanfordInterval :=
  (lowerFour (I.1*J.1) (I.1*J.2) (I.2*J.1) (I.2*J.2),
   upperFour (I.1*J.1) (I.1*J.2) (I.2*J.1) (I.2*J.2))

private theorem four_corners {x y a b c d : ℚ}
    (hax : a≤x) (hxb : x≤b) (hcy : c≤y) (hyd : y≤d) :
    lowerFour (a*c) (a*d) (b*c) (b*d) ≤ x*y ∧
      x*y ≤ upperFour (a*c) (a*d) (b*c) (b*d) := by
  have h₁ : lowerFour (a*c) (a*d) (b*c) (b*d) ≤ a*c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : lowerFour (a*c) (a*d) (b*c) (b*d) ≤ a*d :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : lowerFour (a*c) (a*d) (b*c) (b*d) ≤ b*c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : lowerFour (a*c) (a*d) (b*c) (b*d) ≤ b*d :=
    (min_le_right _ _).trans (min_le_right _ _)
  have u₁ : a*c ≤ upperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have u₂ : a*d ≤ upperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have u₃ : b*c ≤ upperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have u₄ : b*d ≤ upperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_right _ _).trans (le_max_right _ _)
  by_cases hx : 0≤x
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hcy hx)
      by_cases hc : 0≤c
      · exact h₁.trans (mul_le_mul_of_nonneg_right hax hc)
      · exact h₃.trans (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hc))
    · refine (mul_le_mul_of_nonneg_left hyd hx).trans ?_
      by_cases hd : 0≤d
      · exact (mul_le_mul_of_nonneg_right hxb hd).trans u₄
      · exact (mul_le_mul_of_nonpos_right hax (le_of_not_ge hd)).trans u₂
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hx))
      by_cases hd : 0≤d
      · exact h₂.trans (mul_le_mul_of_nonneg_right hax hd)
      · exact h₄.trans (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hd))
    · refine (mul_le_mul_of_nonpos_left hcy (le_of_not_ge hx)).trans ?_
      by_cases hc : 0≤c
      · exact (mul_le_mul_of_nonneg_right hxb hc).trans u₃
      · exact (mul_le_mul_of_nonpos_right hax (le_of_not_ge hc)).trans u₁

theorem rawMul_sound {I J : LanfordInterval} {x y : ℚ} (hx : I.Encloses x) (hy : J.Encloses y) :
    let U := I.rawMul J
    (U.1:ℚ) ≤ ((lanfordIntervalScale:ℚ)*x)*((lanfordIntervalScale:ℚ)*y) ∧
       ((lanfordIntervalScale:ℚ)*x)*((lanfordIntervalScale:ℚ)*y) ≤ (U.2:ℚ) := by
  have h := four_corners hx.1 hx.2 hy.1 hy.2
  simpa only [rawMul,lowerFour,upperFour,Int.cast_min,Int.cast_max,Int.cast_mul] using h

/-- Outward rounding of an interval whose endpoints still
carry one extra scale factor. -/
def roundRaw (I : LanfordInterval) : LanfordInterval :=
  (I.1 / lanfordIntervalScale,-((-I.2) / lanfordIntervalScale))

theorem roundRaw_sound {I : LanfordInterval} {x : ℚ}
    (h₁ : (I.1:ℚ) ≤ (lanfordIntervalScale:ℚ)^2*x)
    (h₂ : (lanfordIntervalScale:ℚ)^2*x ≤ (I.2:ℚ)) : I.roundRaw.Encloses x := by
  have hs : 0<(lanfordIntervalScale:ℚ) := by exact_mod_cast lanfordIntervalScale_pos
  have hl : ((I.1 / lanfordIntervalScale:ℤ):ℚ) * (lanfordIntervalScale:ℚ) ≤ (I.1:ℚ) := by
    exact_mod_cast Int.ediv_mul_le I.1 lanfordIntervalScale_pos.ne'
  have hu : (I.2:ℚ) ≤ (-((-I.2)/lanfordIntervalScale):ℤ)*(lanfordIntervalScale:ℚ) := by
    have hh : (↑((-I.2)/lanfordIntervalScale):ℚ) * (lanfordIntervalScale:ℚ) ≤ -(I.2:ℚ) := by
      exact_mod_cast Int.ediv_mul_le (-I.2) lanfordIntervalScale_pos.ne'
    push_cast
    linarith only [hh]
  unfold Encloses roundRaw
  dsimp
  constructor
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    exact (hl.trans h₁).trans_eq (by ring)
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    exact (by ring : (lanfordIntervalScale:ℚ)*x*(lanfordIntervalScale:ℚ)=
      (lanfordIntervalScale:ℚ)^2*x).trans_le (h₂.trans hu)

def mul (I J : LanfordInterval) : LanfordInterval := (I.rawMul J).roundRaw

@[simp] theorem mul_zero (I : LanfordInterval) : I.mul 0=0 := by
  rcases I with ⟨l,u⟩
  simp [mul,rawMul,roundRaw,lowerFour,upperFour]

theorem mul_sound {I J : LanfordInterval} {x y : ℚ} (hx : I.Encloses x) (hy : J.Encloses y) :
    (I.mul J).Encloses (x*y) := by
  have hh := rawMul_sound hx hy
  dsimp only at hh
  have he : (lanfordIntervalScale:ℚ)^2*(x*y) =
      ((lanfordIntervalScale:ℚ)*x)*((lanfordIntervalScale:ℚ)*y) := by ring
  exact roundRaw_sound (he.symm ▸ hh.1) (he.symm ▸ hh.2)

def absUpper (I : LanfordInterval) : ℤ := max (-I.1) I.2

theorem absUpper_sound {I : LanfordInterval} {x : ℚ} (h : I.Encloses x) :
    (lanfordIntervalScale:ℚ)*|x|≤(I.absUpper:ℚ) := by
  have hs : 0≤(lanfordIntervalScale:ℚ) := by exact_mod_cast lanfordIntervalScale_pos.le
  rw [←abs_of_nonneg hs,←abs_mul,abs_le]
  unfold absUpper
  push_cast
  exact ⟨by linarith only [h.1,le_max_left (-(I.1:ℚ)) (I.2:ℚ)],
    h.2.trans (le_max_right _ _)⟩

#print axioms LanfordInterval.mul_sound
#print axioms LanfordInterval.absUpper_sound

end LanfordInterval
end FeigenbaumTangency
