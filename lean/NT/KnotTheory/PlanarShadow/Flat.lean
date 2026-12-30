import NT.KnotTheory.PlanarShadow.Diagram

namespace Kauffman.Flat

abbrev Arrow := ℕ × ℕ
abbrev String := List Arrow

def cmp (x y : ℕ) : ℤ := if x < y then 1 else if y < x then -1 else 0

theorem cmp_neg (x y : ℕ) : cmp x y = -cmp y x := by
  unfold cmp
  split <;> split <;> simp_all <;> omega

@[simp] theorem cmp_self (x : ℕ) : cmp x x = 0 := by simp [cmp]

theorem cmp_pos {x y : ℕ} (h : x < y) : cmp x y = 1 := by simp [cmp,h]

/-- The cyclic orientation of an ordered triple; repeated entries give zero. -/
def turn (a b c : ℕ) : ℤ := cmp a b + cmp b c + cmp c a

/-- Twice the algebraic linking of two flat arrows with distinct endpoints. -/
def link (e f : Arrow) : ℤ :=
  cmp e.1 f.1 - cmp e.1 f.2 - cmp e.2 f.1 + cmp e.2 f.2

theorem link_turn (e f : Arrow) : link e f = turn e.1 f.1 e.2 - turn e.1 f.2 e.2 := by
  unfold link turn
  rw [cmp_neg f.1 e.2, cmp_neg f.2 e.2]
  ring

theorem link_neg (e f : Arrow) : link e f = -link f e := by
  conv_rhs => unfold link; rw [cmp_neg f.1 e.1, cmp_neg f.2 e.1, cmp_neg f.1 e.2, cmp_neg f.2 e.2]
  unfold link
  ring

@[simp] theorem link_self (e : Arrow) : link e e = 0 := by have h := link_neg e e; omega

def index (s : String) (e : Arrow) : ℤ := (s.map (link e)).sum

@[simp] theorem index_nil (e : Arrow) : index [] e = 0 := rfl
@[simp] theorem index_cons (e f : Arrow) (s : String) :
    index (f::s) e = link e f + index s e := rfl
@[simp] theorem index_append (e : Arrow) (a b : String) :
    index (a++b) e = index a e + index b e := by simp [index]

def coefficientWeight (d z : ℤ) : ℤ := (if z = d then 1 else 0) - (if z = -d then 1 else 0)

@[simp] theorem weight_zero (d : ℤ) : coefficientWeight d 0 = 0 := by
  by_cases h : d = 0 <;> simp [coefficientWeight,h,eq_comm]

@[simp] theorem weight_neg (d z : ℤ) : coefficientWeight d (-z) = -coefficientWeight d z := by
  have eq : -z = d ↔ z = -d := by omega
  simp only [coefficientWeight,eq,neg_inj]
  ring

/-- Coefficient at degree d/2 (when d is even and positive). -/
def coefficient (d : ℤ) (s : String) : ℤ :=
  (s.map (fun e => coefficientWeight d (index s e))).sum

def ends (s : String) : List ℕ := s.flatMap (fun e => [e.1,e.2])

/-- No endpoint of the rest lies between or coincides with the two ends of
this short arc. Either ordering of the pair is allowed. -/
def Gap (a b : ℕ) (s : String) : Prop :=
  a ≠ b ∧ ∀ p ∈ ends s, p < min a b ∨ max a b < p

theorem gap_comparisons {a b : ℕ} {s : String} (h : Gap a b s) {p : ℕ} (hp : p ∈ ends s) :
    cmp a p = cmp b p := by
  rcases h.2 p hp with hlt | hgt
  · simp [cmp, (lt_min_iff.mp hlt).1, (lt_min_iff.mp hlt).2, Nat.not_lt.mpr (lt_min_iff.mp hlt).1.le,
      Nat.not_lt.mpr (lt_min_iff.mp hlt).2.le]
  · simp [cmp, (max_lt_iff.mp hgt).1, (max_lt_iff.mp hgt).2]

theorem ends_left {s : String} {e : Arrow} (he : e ∈ s) : e.1 ∈ ends s :=
  List.mem_flatMap.mpr ⟨e,he,by simp⟩
theorem ends_right {s : String} {e : Arrow} (he : e ∈ s) : e.2 ∈ ends s :=
  List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem index_eq_of_link_eq {s : String} {e f : Arrow} (h : ∀ g ∈ s, link e g = link f g) :
    index s e = index s f := by
  unfold index
  rw [List.map_congr_left h]

theorem sum_index_zero {s : String} {e f : Arrow} (h : ∀ g ∈ s, link e g + link f g = 0) :
    index s e + index s f = 0 := by
  induction s with
  | nil => simp
  | cons g gs ih =>
    have hg := h g (by simp)
    have hgs := ih (fun x hx => h x (by simp [hx]))
    simp only [index_cons]
    omega

theorem append_coefficient (d : ℤ) (new s : String)
    (h : ∀ e ∈ s, index new e = 0) :
    coefficient d (new ++ s) =
      (new.map (fun e => coefficientWeight d (index (new ++ s) e))).sum + coefficient d s := by
  unfold coefficient
  rw [List.map_append, List.sum_append]
  congr 1
  congr 1
  apply List.map_congr_left
  intro e he
  rw [index_append, h e he, zero_add]

theorem curl_preserves (d : ℤ) {a b : ℕ} {s : String} (h : Gap a b s) :
    coefficient d ((a,b)::s) = coefficient d s := by
  have hz e (he : e ∈ s) : link (a,b) e = 0 := by
    unfold link
    change cmp a e.1 - cmp a e.2 - cmp b e.1 + cmp b e.2 = 0
    rw [gap_comparisons h (ends_left he), gap_comparisons h (ends_right he)]
    ring
  have hi : index s (a,b) = 0 := by
    induction s with
    | nil => rfl
    | cons e es ih =>
      simp only [index_cons]
      rw [hz e (by simp), zero_add]
      exact ih ⟨h.1, fun x hx => h.2 x (by simp [ends] at hx ⊢; exact Or.inr (Or.inr hx))⟩
        (fun e he => hz e (by simp [he]))
  change coefficient d ([(a,b)] ++ s) = _
  rw [append_coefficient d _ _ (fun e he => by simpa [link_neg e (a,b)] using hz e he)]
  simp [hi]

theorem bigon_preserves (d : ℤ) {a a' b b' : ℕ} {s : String}
    (ha : Gap a a' s) (hb : Gap b b' s) :
    coefficient d ([(a,b),(b',a')] ++ s) = coefficient d s := by
  let e : Arrow := (a,b)
  let f : Arrow := (b',a')
  have hz g (hg : g ∈ s) : link e g + link f g = 0 := by
    unfold link e f
    change cmp a g.1 - cmp a g.2 - cmp b g.1 + cmp b g.2 +
      (cmp b' g.1 - cmp b' g.2 - cmp a' g.1 + cmp a' g.2) = 0
    rw [gap_comparisons ha (ends_left hg), gap_comparisons ha (ends_right hg),
      gap_comparisons hb (ends_left hg), gap_comparisons hb (ends_right hg)]
    ring
  have hidx := sum_index_zero hz
  have hnew g (hg : g ∈ s) : index [e,f] g = 0 := by
    simp only [index_cons,index_nil,add_zero]
    rw [link_neg g e,link_neg g f]
    have := hz g hg
    omega
  have he : index ([e,f] ++ s) e = link e f + index s e := by simp
  have hf : index ([e,f] ++ s) f = -(link e f + index s e) := by
    simp only [index_append,index_cons,index_nil,link_self,add_zero]
    rw [link_neg f e]
    omega
  change coefficient d ([e,f] ++ s) = _
  rw [append_coefficient d _ _ hnew]
  change coefficientWeight d (index ([e,f] ++ s) e) +
    (coefficientWeight d (index ([e,f] ++ s) f) + 0) + coefficient d s = _
  rw [he,hf,weight_neg]
  omega

def triangleBefore (a A b B c C : ℕ) : String := [(A,b),(B,c),(C,a)]
def triangleAfter (a A b B c C : ℕ) : String := [(a,B),(b,C),(c,A)]

theorem cmp_pair_replacements {a A b B : ℕ}
    (ha : cmp A b = cmp a b ∧ cmp A B = cmp a B)
    (hb : cmp B a = cmp b a) :
    cmp A b = cmp a b ∧ cmp a B = cmp a b ∧ cmp A B = cmp a b := by
  have h : cmp a B = cmp a b := by
    rw [cmp_neg a B, cmp_neg a b, hb]
  exact ⟨ha.1,h,ha.2.trans h⟩

theorem triangle_first_zero {a A b B c C : ℕ} {s : String}
    (aa : a < A) (bb : b < B)
    (ha : Gap a A ([(b,B),(c,C)] ++ s)) (hb : Gap b B ([(c,C),(a,A)] ++ s))
    (hc : Gap c C ([(a,A),(b,B)] ++ s)) :
    index (triangleBefore a A b B c C) (A,b) = 0 ∧
    index (triangleAfter a A b B c C) (a,B) = 0 := by
  have hAB := cmp_pair_replacements
    ⟨(gap_comparisons ha (p := b) (by simp [ends])).symm,
     (gap_comparisons ha (p := B) (by simp [ends])).symm⟩
    (gap_comparisons hb (p := a) (by simp [ends])).symm
  have hAC := cmp_pair_replacements
    ⟨(gap_comparisons ha (p := c) (by simp [ends])).symm,
     (gap_comparisons ha (p := C) (by simp [ends])).symm⟩
    (gap_comparisons hc (p := a) (by simp [ends])).symm
  have hBC := cmp_pair_replacements
    ⟨(gap_comparisons hb (p := c) (by simp [ends])).symm,
     (gap_comparisons hb (p := C) (by simp [ends])).symm⟩
    (gap_comparisons hc (p := b) (by simp [ends])).symm
  constructor
  · simp only [triangleBefore, index_cons, index_nil, link_self, zero_add, add_zero]
    simp only [link, hAB.2.2, hAC.1, hAC.2.2, hBC.2.1, cmp_pos bb]
    rw [cmp_neg A a, cmp_pos aa, cmp_neg b a]
    ring
  · simp only [triangleAfter, index_cons, index_nil, link_self, zero_add, add_zero]
    simp only [link, hAC.2.1, hBC.1, hBC.2.2, cmp_pos aa]
    rw [cmp_neg B b, cmp_pos bb, cmp_neg B A, hAB.2.2]
    ring

theorem gap_rest {a A : ℕ} {t s : String} (h : Gap a A (t ++ s)) : Gap a A s :=
  ⟨h.1,fun _ hp => h.2 _ (by rw [ends, List.flatMap_append, List.mem_append]; exact Or.inr hp)⟩

theorem triangle_external {a A b B : ℕ} {s : String}
    (ha : Gap a A s) (hb : Gap b B s) {e : Arrow} (he : e ∈ s) :
    link (A,b) e = link (a,B) e := by
  unfold link
  change cmp A e.1 - cmp A e.2 - cmp b e.1 + cmp b e.2 =
    cmp a e.1 - cmp a e.2 - cmp B e.1 + cmp B e.2
  rw [gap_comparisons ha (ends_left he), gap_comparisons ha (ends_right he),
    gap_comparisons hb (ends_left he), gap_comparisons hb (ends_right he)]

theorem triangle_preserves (d : ℤ) {a A b B c C : ℕ} {s : String}
    (aa : a < A) (bb : b < B) (cc : c < C)
    (ha : Gap a A ([(b,B),(c,C)] ++ s)) (hb : Gap b B ([(c,C),(a,A)] ++ s))
    (hc : Gap c C ([(a,A),(b,B)] ++ s)) :
    coefficient d (triangleBefore a A b B c C ++ s) =
    coefficient d (triangleAfter a A b B c C ++ s) := by
  let before := triangleBefore a A b B c C
  let after := triangleAfter a A b B c C
  have he₁ : ∀ e ∈ s, link (A,b) e = link (a,B) e :=
    fun _ he => triangle_external (gap_rest ha) (gap_rest hb) he
  have he₂ : ∀ e ∈ s, link (B,c) e = link (b,C) e :=
    fun _ he => triangle_external (gap_rest hb) (gap_rest hc) he
  have he₃ : ∀ e ∈ s, link (C,a) e = link (c,A) e :=
    fun _ he => triangle_external (gap_rest hc) (gap_rest ha) he
  have h₁ := triangle_first_zero aa bb ha hb hc
  have h₂ := triangle_first_zero bb cc hb hc ha
  have h₃ := triangle_first_zero cc aa hc ha hb
  have hrotate {e x y z : Arrow} : index [x,y,z] e = index [y,z,x] e := by
    simp [add_comm,add_left_comm]
  have hi₁ : index (before ++ s) (A,b) = index (after ++ s) (a,B) := by
    simp only [index_append,before,after,h₁.1,h₁.2,zero_add]
    exact index_eq_of_link_eq he₁
  have hi₂ : index (before ++ s) (B,c) = index (after ++ s) (b,C) := by
    have hL : index before (B,c) = 0 := hrotate.trans h₂.1
    have hR : index after (b,C) = 0 := hrotate.trans h₂.2
    simpa only [index_append,hL,hR,zero_add] using index_eq_of_link_eq he₂
  have hi₃ : index (before ++ s) (C,a) = index (after ++ s) (c,A) := by
    have hL : index before (C,a) = 0 := hrotate.trans (hrotate.trans h₃.1)
    have hR : index after (c,A) = 0 := hrotate.trans (hrotate.trans h₃.2)
    simpa only [index_append,hL,hR,zero_add] using index_eq_of_link_eq he₃
  have hr : ∀ e ∈ s, index (before ++ s) e = index (after ++ s) e := by
    intro e he
    simp only [index_append,before,after,triangleBefore,triangleAfter,index_cons,index_nil]
    have hsep {x y : Arrow} (h : link x e = link y e) : link e x = link e y := by
      rw [link_neg e x,link_neg e y,h]
    rw [hsep (he₁ e he),hsep (he₂ e he),hsep (he₃ e he)]
  change coefficient d (before ++ s) = coefficient d (after ++ s)
  unfold coefficient
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append]
  congr 1
  · change coefficientWeight d (index (before ++ s) (A,b)) +
      (coefficientWeight d (index (before ++ s) (B,c)) +
       (coefficientWeight d (index (before ++ s) (C,a)) + 0)) =
      coefficientWeight d (index (after ++ s) (a,B)) +
      (coefficientWeight d (index (after ++ s) (b,C)) +
       (coefficientWeight d (index (after ++ s) (c,A)) + 0))
    rw [hi₁,hi₂,hi₃]
  · congr 1
    exact List.map_congr_left fun e he => congrArg (coefficientWeight d) (hr e he)

def mapArrow (f : ℕ → ℕ) (e : Arrow) : Arrow := (f e.1,f e.2)

def PreservesTurn (f : ℕ → ℕ) (s : String) : Prop :=
  ∀ x ∈ ends s, ∀ y ∈ ends s, ∀ z ∈ ends s, turn (f x) (f y) (f z) = turn x y z

theorem relabel_preserves (d : ℤ) {s : String} {f : ℕ → ℕ} (h : PreservesTurn f s) :
    coefficient d (s.map (mapArrow f)) = coefficient d s := by
  have hi {x : Arrow} (hx : x ∈ s) : index (s.map (mapArrow f)) (mapArrow f x) = index s x := by
    unfold index
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_apply,link_turn,mapArrow]
    rw [h _ (ends_left hx) _ (ends_left hy) _ (ends_right hx),
        h _ (ends_left hx) _ (ends_right hy) _ (ends_right hx)]
  unfold coefficient
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun x hx => congrArg (coefficientWeight d) (hi hx)

theorem perm_preserves (d : ℤ) {s t : String} (h : s.Perm t) :
    coefficient d s = coefficient d t := by
  have hi (e : Arrow) : index s e = index t e := (h.map (link e)).sum_eq
  unfold coefficient
  calc
    _ = (s.map fun e => coefficientWeight d (index t e)).sum := by simp only [hi]
    _ = _ := (h.map _).sum_eq

/-- Elementary changes of a Turaev string (Section 2.3). Endpoints are
listed in a linear cut of the circle, and may be relabeled by any cyclic
order preserving injection of the used endpoints. Arrow-list order is
irrelevant. The small arcs in a move can all be kept away from one cut. -/
inductive Move : String → String → Prop
  | reorder {s t} (h : s.Perm t) : Move s t
  | relabel {s} (f : ℕ → ℕ) (hi : Set.InjOn f {x | x ∈ ends s})
      (h : PreservesTurn f s) : Move s (s.map (mapArrow f))
  | curl {s a b} (h : Gap a b s) : Move s ((a,b)::s)
  | bigon {s a A b B} (ha : Gap a A ((b,B)::s)) (hb : Gap b B ((a,A)::s)) :
      Move s ([(a,b),(B,A)] ++ s)
  | triangle {s a A b B c C} (aa : a < A) (bb : b < B) (cc : c < C)
      (ha : Gap a A ([(b,B),(c,C)] ++ s)) (hb : Gap b B ([(c,C),(a,A)] ++ s))
      (hc : Gap c C ([(a,A),(b,B)] ++ s)) :
      Move (triangleBefore a A b B c C ++ s) (triangleAfter a A b B c C ++ s)

theorem move_preserves (d : ℤ) {s t : String} (h : Move s t) :
    coefficient d s = coefficient d t := by
  cases h with
  | reorder h => exact perm_preserves d h
  | relabel f hi h => exact (relabel_preserves d h).symm
  | curl h => exact (curl_preserves d h).symm
  | bigon ha hb => exact (bigon_preserves d (gap_rest (t := [_]) ha) (gap_rest (t := [_]) hb)).symm
  | triangle aa bb cc ha hb hc => exact triangle_preserves d aa bb cc ha hb hc

def Homotopic := Relation.EqvGen Move

theorem homotopy_preserves (d : ℤ) {s t : String} (h : Homotopic s t) :
    coefficient d s = coefficient d t := by
  induction h with
  | rel _ _ h => exact move_preserves d h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def cyclicInterior (a b x : ℕ) : Bool :=
  if a < b then decide (a < x ∧ x < b)
  else decide (a < x ∨ x < b)

private theorem twice_interior (a b x : ℕ)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    cmp a x - cmp b x + cmp b a + 1 =
    (if cyclicInterior a b x then 2 else 0) := by
  obtain h₁ | h₁ := lt_or_gt_of_ne hab <;>
    obtain h₂ | h₂ := lt_or_gt_of_ne hax <;>
    obtain h₃ | h₃ := lt_or_gt_of_ne hbx <;>
    simp [cmp,cyclicInterior,h₁,h₂,h₃,not_lt_of_ge h₁.le,not_lt_of_ge h₂.le,not_lt_of_ge h₃.le] <;> omega

theorem link_eq_twice_cyclicCount (a b c d : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    link (a,b) (c,d) =
      (if cyclicInterior a b c then 2 else 0) - (if cyclicInterior a b d then 2 else 0) := by
  rw [← twice_interior a b c hab hac hbc, ← twice_interior a b d hab had hbd]
  unfold link
  simp only []
  ring

theorem witness_flat_coefficients :
    coefficient 4 (flatArrowCode diagramVisits (List.range 8)) = 2 ∧
    coefficient 8 (flatArrowCode diagramVisits (List.range 8)) = -1 := by
  rw [projected_arrows]
  decide

theorem witness_nontrivial_flat : ¬ Homotopic (flatArrowCode diagramVisits (List.range 8)) [] := by
  intro h
  have he := homotopy_preserves 4 h
  rw [witness_flat_coefficients.1] at he
  exact (by decide : ¬ (2 : ℤ) = 0) he

#print axioms witness_nontrivial_flat
#print axioms curl_preserves
#print axioms bigon_preserves

end Kauffman.Flat
