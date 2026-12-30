import NT.DynamicalSystems.InformationDimension.GridGeometry

open Set Real

namespace FOY
noncomputable section

structure Strips where
  param : Params
  offset : Bool → ℝ
  gap : ℝ
  gap_pos : 0 < gap
  lower : ∀ i, 0 ≤ offset i
  upper : ∀ i, offset i + exp (-(if i then param.a₁ else param.a₀)) ≤ 1
  separated : offset false + exp (-param.a₀) + gap ≤ offset true ∨
    offset true + exp (-param.a₁) + gap ≤ offset false

namespace Strips

variable (B : Strips)

def step (i : Bool) : ℝ := if i then B.param.a₁ else B.param.a₀
def scale (i : Bool) : ℝ := exp (-B.step i)
def cost (w : List Bool) : ℝ := (w.map B.step).sum
def span (w : List Bool) : ℝ := exp (-B.cost w)

def mapWord : List Bool → ℝ → ℝ
  | [], x => x
  | i::w, x => B.offset i + B.scale i*mapWord w x

theorem step_pos (i : Bool) : 0 < B.step i := by
  cases i
  · exact B.param.a₀_pos
  · exact B.param.a₁_pos

theorem scale_pos (i : Bool) : 0 < B.scale i := exp_pos _
theorem span_pos (w : List Bool) : 0 < B.span w := exp_pos _

theorem cost_append (u v : List Bool) : B.cost (u++v)=B.cost u+B.cost v := by simp [cost]
theorem span_cons (i : Bool) (w : List Bool) : B.span (i::w)=B.scale i*B.span w := by
  unfold span scale cost
  rw [List.map_cons,List.sum_cons,neg_add,exp_add]

theorem mapWord_normalized {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (w : List Bool) :
    B.mapWord w x∈Icc (0:ℝ) 1 := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    change 0 ≤ B.offset i+B.scale i*B.mapWord w x ∧ B.offset i+B.scale i*B.mapWord w x ≤ 1
    exact ⟨add_nonneg (B.lower i) (mul_nonneg (B.scale_pos i).le ih.1),
      (add_le_add (le_refl _) (mul_le_of_le_one_right (B.scale_pos i).le ih.2)).trans (B.upper i)⟩

theorem mapWord_append (u v : List Bool) (x : ℝ) :
    B.mapWord (u++v) x=B.mapWord u (B.mapWord v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,mapWord,ih]

theorem mapWord_difference (w : List Bool) (x y : ℝ) :
    B.mapWord w x-B.mapWord w y=B.span w*(x-y) := by
  induction w with
  | nil => simp [mapWord,span,cost]
  | cons i w ih =>
    rw [mapWord,mapWord,span_cons, mul_assoc, ← ih]
    ring

theorem first_branch_gap {i j : Bool} (hij : i≠j) {x y : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    B.gap ≤ |(B.offset i+B.scale i*x)-(B.offset j+B.scale j*y)| := by
  have h₁ := mul_nonneg (B.scale_pos i).le hx.1
  have h₂ := mul_nonneg (B.scale_pos j).le hy.1
  have h₃ := mul_le_of_le_one_right (B.scale_pos i).le hx.2
  have h₄ := mul_le_of_le_one_right (B.scale_pos j).le hy.2
  apply le_abs.mpr
  have hs := B.separated
  cases i <;> cases j
  · exact (hij rfl).elim
  · change B.offset false+B.scale false+B.gap ≤ B.offset true ∨
        B.offset true+B.scale true+B.gap ≤ B.offset false at hs
    rcases hs with hs|hs
    · right; linarith only [h₃,h₂,hs]
    · left; linarith only [h₁,h₄,hs]
  · change B.offset false+B.scale false+B.gap ≤ B.offset true ∨
        B.offset true+B.scale true+B.gap ≤ B.offset false at hs
    rcases hs with hs|hs
    · left; linarith only [h₁,h₄,hs]
    · right; linarith only [h₃,h₂,hs]
  · exact (hij rfl).elim

def Stops (t : ℝ) (w : List Bool) : Prop :=
  t ≤ B.cost w ∧ ∀ u v : List Bool, v≠[] → w=u++v → B.cost u<t

theorem diverge (u v : List Bool) (hU : ¬∃ t, v=u++t) (hV : ¬∃ t, u=v++t) :
    ∃ p a b u' v', a≠b ∧ u=p++a::u' ∧ v=p++b::v' := by
  induction u generalizing v with
  | nil => exact (hU ⟨v,rfl⟩).elim
  | cons a u ih =>
    cases v with
    | nil => exact (hV ⟨a::u,rfl⟩).elim
    | cons b v =>
      by_cases h : a=b
      · subst b
        have hu : ¬∃ t, v=u++t := by
          rintro ⟨t,rfl⟩
          exact hU ⟨t,rfl⟩
        have hv : ¬∃ t, u=v++t := by
          rintro ⟨t,rfl⟩
          exact hV ⟨t,rfl⟩
        obtain ⟨p,i,j,u',v',hij,heU,heV⟩ := ih v hu hv
        exact ⟨a::p,i,j,u',v',hij,congrArg (List.cons a) heU,congrArg (List.cons a) heV⟩
      · exact ⟨[],a,b,u,v,h,rfl,rfl⟩

theorem stopped_gap {t : ℝ} {u v : List Bool} (hu : B.Stops t u) (hv : B.Stops t v)
    (hne : u≠v) {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    B.gap*exp (-t) < |B.mapWord u x-B.mapWord v y| := by
  have hU : ¬∃ w, v=u++w := by
    rintro ⟨w,hw⟩
    by_cases he : w=[]
    · simp [he] at hw
      exact hne hw.symm
    · exact (not_lt_of_ge hu.1) (hv.2 _ _ he hw)
  have hV : ¬∃ w, u=v++w := by
    rintro ⟨w,hw⟩
    by_cases he : w=[]
    · simp [he] at hw
      exact hne hw
    · exact (not_lt_of_ge hv.1) (hu.2 _ _ he hw)
  obtain ⟨p,i,j,u',v',hij,heU,heV⟩ := diverge u v hU hV
  have hCost := hu.2 p (i::u') (by simp) heU
  have hPrefix : exp (-t)<B.span p := exp_lt_exp.mpr (neg_lt_neg hCost)
  have hGap := B.first_branch_gap hij (B.mapWord_normalized hx u') (B.mapWord_normalized hy v')
  rw [heU,heV,mapWord_append,mapWord_append,mapWord_difference,abs_mul,abs_of_pos (B.span_pos p)]
  calc
    _ < B.span p*B.gap := by
      rw [mul_comm B.gap]
      exact mul_lt_mul_of_pos_right hPrefix B.gap_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left hGap (B.span_pos p).le

theorem no_grid_collision {t ε : ℝ} (hε : 0<ε) (hscale : Real.sqrt 2*ε≤B.gap*exp (-t))
    {u v : List Bool} (hu : B.Stops t u) (hv : B.Stops t v) (hne : u≠v)
    {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (θ φ : ℝ) :
    gridIndex ε (annularPoint (B.mapWord u x) θ) ≠
      gridIndex ε (annularPoint (B.mapWord v y) φ) :=
  radial_gap_avoids_cell hε (B.mapWord_normalized hx u).1 (B.mapWord_normalized hy v).1
    (hscale.trans_lt (B.stopped_gap hu hv hne hx hy))

#print axioms stopped_gap
#print axioms no_grid_collision

end Strips
end
end FOY
