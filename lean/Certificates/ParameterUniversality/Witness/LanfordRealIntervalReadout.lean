import Witness.LanfordDirectedIntervals

namespace FeigenbaumTangency.LanfordInterval

/-- The fixed point grid brackets a real argument, not only a rational one. -/
def InReal (I : LanfordInterval) (x : ℝ) : Prop :=
  (I.1:ℝ) ≤ (lanfordIntervalScale:ℝ)*x ∧ (lanfordIntervalScale:ℝ)*x ≤ (I.2:ℝ)

theorem embed_real (x : ℚ) : (embed x).InReal (x:ℝ) := by
  have h := embed_sound x
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

@[simp] theorem zero_real : (0:LanfordInterval).InReal 0 := by simp [InReal]

theorem add_real {I J : LanfordInterval} {x y : ℝ} (hx : I.InReal x) (hy : J.InReal y) :
    (I+J : LanfordInterval).InReal (x+y) := by
  unfold InReal at *
  change ((I.1+J.1:ℤ):ℝ) ≤ (lanfordIntervalScale:ℝ)*(x+y) ∧
    (lanfordIntervalScale:ℝ)*(x+y) ≤ ((I.2+J.2:ℤ):ℝ)
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem neg_real {I : LanfordInterval} {x : ℝ} (hx : I.InReal x) :
    (I.neg).InReal (-x) := by
  unfold InReal neg at *
  push_cast
  rw [mul_neg]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

private def realLowerFour {α : Type*} [LinearOrder α] (a b c d : α) : α := min (min a b) (min c d)
private def realUpperFour {α : Type*} [LinearOrder α] (a b c d : α) : α := max (max a b) (max c d)

private theorem four_corners {x y a b c d : ℝ}
    (hax : a≤x) (hxb : x≤b) (hcy : c≤y) (hyd : y≤d) :
    realLowerFour (a*c) (a*d) (b*c) (b*d) ≤ x*y ∧
      x*y ≤ realUpperFour (a*c) (a*d) (b*c) (b*d) := by
  have h₁ : realLowerFour (a*c) (a*d) (b*c) (b*d) ≤ a*c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : realLowerFour (a*c) (a*d) (b*c) (b*d) ≤ a*d :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : realLowerFour (a*c) (a*d) (b*c) (b*d) ≤ b*c :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : realLowerFour (a*c) (a*d) (b*c) (b*d) ≤ b*d :=
    (min_le_right _ _).trans (min_le_right _ _)
  have u₁ : a*c ≤ realUpperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have u₂ : a*d ≤ realUpperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have u₃ : b*c ≤ realUpperFour (a*c) (a*d) (b*c) (b*d) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have u₄ : b*d ≤ realUpperFour (a*c) (a*d) (b*c) (b*d) :=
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

theorem rawMul_real {I J : LanfordInterval} {x y : ℝ} (hx : I.InReal x) (hy : J.InReal y) :
    let U := I.rawMul J
    (U.1:ℝ) ≤ ((lanfordIntervalScale:ℝ)*x)*((lanfordIntervalScale:ℝ)*y) ∧
       ((lanfordIntervalScale:ℝ)*x)*((lanfordIntervalScale:ℝ)*y) ≤ (U.2:ℝ) := by
  have h := four_corners hx.1 hx.2 hy.1 hy.2
  change ((realLowerFour (I.1*J.1) (I.1*J.2) (I.2*J.1) (I.2*J.2) : ℤ):ℝ) ≤ _ ∧
    _ ≤ ((realUpperFour (I.1*J.1) (I.1*J.2) (I.2*J.1) (I.2*J.2) : ℤ):ℝ)
  simpa only [realLowerFour,realUpperFour,Int.cast_min,Int.cast_max,Int.cast_mul] using h

theorem roundRaw_real {I : LanfordInterval} {x : ℝ}
    (h₁ : (I.1:ℝ) ≤ (lanfordIntervalScale:ℝ)^2*x)
    (h₂ : (lanfordIntervalScale:ℝ)^2*x ≤ (I.2:ℝ)) : I.roundRaw.InReal x := by
  have hs : 0<(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos
  have hl : ((I.1 / lanfordIntervalScale:ℤ):ℝ) * (lanfordIntervalScale:ℝ) ≤ (I.1:ℝ) := by
    exact_mod_cast Int.ediv_mul_le I.1 lanfordIntervalScale_pos.ne'
  have hu : (I.2:ℝ) ≤ (-((-I.2)/lanfordIntervalScale):ℤ)*(lanfordIntervalScale:ℝ) := by
    have hh : (↑((-I.2)/lanfordIntervalScale):ℝ) * (lanfordIntervalScale:ℝ) ≤ -(I.2:ℝ) := by
      exact_mod_cast Int.ediv_mul_le (-I.2) lanfordIntervalScale_pos.ne'
    push_cast
    linarith only [hh]
  unfold InReal roundRaw
  dsimp
  constructor
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    exact (hl.trans h₁).trans_eq (by ring)
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    exact (by ring : (lanfordIntervalScale:ℝ)*x*(lanfordIntervalScale:ℝ)=
      (lanfordIntervalScale:ℝ)^2*x).trans_le (h₂.trans hu)

theorem mul_real {I J : LanfordInterval} {x y : ℝ} (hx : I.InReal x) (hy : J.InReal y) :
    (I.mul J).InReal (x*y) := by
  have hh := rawMul_real hx hy
  dsimp only at hh
  have he : (lanfordIntervalScale:ℝ)^2*(x*y) =
      ((lanfordIntervalScale:ℝ)*x)*((lanfordIntervalScale:ℝ)*y) := by ring
  exact roundRaw_real (he.symm ▸ hh.1) (he.symm ▸ hh.2)

theorem absUpper_real {I : LanfordInterval} {x : ℝ} (h : I.InReal x) :
    (lanfordIntervalScale:ℝ)*|x|≤(I.absUpper:ℝ) := by
  have hs : 0≤(lanfordIntervalScale:ℝ) := by exact_mod_cast lanfordIntervalScale_pos.le
  rw [←abs_of_nonneg hs,←abs_mul,abs_le]
  unfold absUpper
  push_cast
  exact ⟨by linarith only [h.1,le_max_left (-(I.1:ℝ)) (I.2:ℝ)],
    h.2.trans (le_max_right _ _)⟩

/-- Horner evaluation and its formal derivative at the same argument. -/
def hornerValue : List ℝ → ℝ → ℝ × ℝ
  | [], _ => (0,0)
  | a::as, x =>
    let r := hornerValue as x
    (a+x*r.1,r.1+x*r.2)

def hornerBox : List LanfordInterval → LanfordInterval → LanfordInterval × LanfordInterval
  | [], _ => (0,0)
  | a::as, x =>
    let r := hornerBox as x
    (a+x.mul r.1,r.1+x.mul r.2)

theorem hornerValue_deriv (as : List ℝ) (x : ℝ) :
    HasDerivAt (fun z => (hornerValue as z).1) (hornerValue as x).2 x := by
  induction as with
  | nil => exact hasDerivAt_const _ _
  | cons a as ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add a
    simpa [hornerValue, id, add_comm, mul_comm] using h

theorem hornerBox_real {as : List LanfordInterval} {rs : List ℝ}
    (h : List.Forall₂ InReal as rs) {x : LanfordInterval} {z : ℝ} (hz : x.InReal z) :
    let y := hornerBox as x
    y.1.InReal (hornerValue rs z).1 ∧ y.2.InReal (hornerValue rs z).2 := by
  induction h with
  | nil => exact ⟨zero_real,zero_real⟩
  | cons ha hr ih =>
    exact ⟨add_real ha (mul_real hz ih.1),add_real ih.1 (mul_real hz ih.2)⟩

#print axioms mul_real
#print axioms hornerBox_real
#print axioms hornerValue_deriv
end FeigenbaumTangency.LanfordInterval
