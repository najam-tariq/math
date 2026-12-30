import NT.MetricGeometry.SparseBranches.RealWormholes
import Mathlib.Topology.MetricSpace.Defs

open Set
namespace SparseBranching
noncomputable section

abbrev RawPoint (n : ℕ) := RealPosition × Sheet n

/-- Finite routes in the glued intervals. Horizontal motion pays
arclength, and a sheet transition is free exactly when all changed
bits are erased at that position. -/
inductive Route (n : ℕ) : RawPoint n → RawPoint n → ℝ → Prop
  | along (x y : RealPosition) (s : Sheet n) :
      Route n (x,s) (y,s) |x.val-y.val|
  | switch (x : RealPosition) (s u : Sheet n)
      (h : ∀ j, x∉wormholeSet n j → s j=u j) :
      Route n (x,s) (x,u) 0
  | join {p q r : RawPoint n} {a b : ℝ} (h : Route n p q a) (g : Route n q r b) :
      Route n p r (a+b)

variable {n : ℕ}

theorem Route.refl (p : RawPoint n) : Route n p p 0 :=
  .switch p.1 p.2 p.2 fun _ _ => rfl

theorem Route.reverse {p q : RawPoint n} {a : ℝ} (h : Route n p q a) :
    Route n q p a := by
  induction h with
  | along x y s =>
    rw [abs_sub_comm]
    exact .along y x s
  | switch x s u h =>
    exact .switch x u s (fun j hj => (h j hj).symm)
  | @join p q r a b h g hi gi =>
    rw [add_comm]
    exact .join gi hi

theorem Route.coordinate_le {p q : RawPoint n} {a : ℝ} (h : Route n p q a) :
    |p.1.val-q.1.val|≤a := by
  induction h with
  | along x y s => rfl
  | switch x s u h => simp
  | @join p q r a b h g hi gi =>
    exact (abs_sub_le p.1.val q.1.val r.1.val).trans (add_le_add hi gi)

theorem Route.nonneg {p q : RawPoint n} {a : ℝ} (h : Route n p q a) : 0≤a :=
  (abs_nonneg _).trans h.coordinate_le

/-- Every route between different values of a sheet bit reaches a
wormhole for that bit, at distance from the starting base position no
greater than its route length. -/
theorem Route.changedBit_witness {p q : RawPoint n} {a : ℝ} (h : Route n p q a)
    (j : BranchBit n) (hj : p.2 j≠q.2 j) :
    ∃ x∈wormholeSet n j, |p.1.val-x.val|≤a := by
  induction h with
  | along x y s => exact (hj rfl).elim
  | switch x s u hs =>
    exact ⟨x,by by_contra hx; exact hj (hs _ hx),by simp⟩
  | @join p q r a b h g hi gi =>
    by_cases hp : p.2 j=q.2 j
    · obtain ⟨x,hx,hx'⟩ := gi fun he => hj (hp.trans he)
      exact ⟨x,hx,(abs_sub_le p.1.val q.1.val x.val).trans
        (add_le_add h.coordinate_le hx')⟩
    · obtain ⟨x,hx,hx'⟩ := hi hp
      exact ⟨x,hx,hx'.trans (le_add_of_nonneg_right g.nonneg)⟩

def Routable (p q : RawPoint n) : Prop := ∃ a,Route n p q a

theorem Routable.trans {p q r : RawPoint n} (h : Routable p q) (g : Routable q r) :
    Routable p r := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,.join ha hb⟩

theorem Routable.along (x y : RealPosition) (s : Sheet n) : Routable (x,s) (y,s) :=
  ⟨_,Route.along _ _ _⟩

theorem routable_update_bit (x : RealPosition) (s : Sheet n) (j : BranchBit n) (b : Bool) :
    Routable (x,s) (x,Function.update s j b) := by
  obtain ⟨y,hy⟩ := wormholeSet_nonempty n j
  have hs : Route n (y,s) (y,Function.update s j b) 0 := by
    apply Route.switch
    intro k hk
    have hm : k≠j := by
      intro he
      exact hk (he.symm ▸ hy)
    rw [Function.update_of_ne hm]
  exact (Routable.along x y s).trans (Routable.trans ⟨0,hs⟩
    (Routable.along y x (Function.update s j b)))

lemma routable_override (x : RealPosition) (s t : Sheet n) (S : Finset (BranchBit n)) :
    Routable (x,s) (x,fun j => if j∈S then t j else s j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty,if_false] using
      (⟨0,Route.refl (x,s)⟩ : Routable (x,s) (x,s))
  | @insert i S hi hh =>
    let u : Sheet n := fun j => if j∈S then t j else s j
    have he : Function.update u i (t i)=(fun j => if j∈insert i S then t j else s j) := by
      funext j
      by_cases h : j=i
      · subst j
        simp
      · simp [u,Finset.mem_insert,h]
    rw [← he]
    exact hh.trans (routable_update_bit x u i (t i))

theorem all_routable (p q : RawPoint n) : Routable p q := by
  have h := routable_override p.1 p.2 q.2 Finset.univ
  simp only [Finset.mem_univ,if_true] at h
  exact h.trans (Routable.along p.1 q.1 q.2)

def routeDistance (p q : RawPoint n) : ℝ := sInf {a | Route n p q a}

theorem routeDistance_bddBelow (p q : RawPoint n) : BddBelow {a | Route n p q a} :=
  ⟨0,fun _ h => h.nonneg⟩

theorem routeDistance_le {p q : RawPoint n} {a : ℝ} (h : Route n p q a) :
    routeDistance p q≤a := csInf_le (routeDistance_bddBelow p q) h

theorem routeDistance_lower {p q : RawPoint n} {a : ℝ} (h : ∀ b,Route n p q b → a≤b) :
    a≤routeDistance p q := le_csInf (all_routable p q) h

theorem routeDistance_nonneg (p q : RawPoint n) : 0≤routeDistance p q :=
  routeDistance_lower fun _ h => h.nonneg

theorem routeDistance_coordinate (p q : RawPoint n) : |p.1.val-q.1.val|≤routeDistance p q :=
  routeDistance_lower fun _ h => h.coordinate_le

theorem routeDistance_refl (p : RawPoint n) : routeDistance p p=0 :=
  le_antisymm (routeDistance_le (Route.refl p)) (routeDistance_nonneg _ _)

theorem routeDistance_comm (p q : RawPoint n) : routeDistance p q=routeDistance q p := by
  unfold routeDistance
  congr 1
  ext a
  exact ⟨Route.reverse,Route.reverse⟩

theorem exists_route_lt {p q : RawPoint n} {a : ℝ} (h : routeDistance p q<a) :
    ∃ b,Route n p q b ∧ b<a :=
  (csInf_lt_iff (routeDistance_bddBelow p q) (all_routable p q)).mp h

theorem routeDistance_triangle (p q r : RawPoint n) :
    routeDistance p r≤routeDistance p q+routeDistance q r := by
  by_contra! h
  let ε := (routeDistance p r-(routeDistance p q+routeDistance q r))/2
  obtain ⟨a,ha,ha'⟩ := exists_route_lt (p:=p) (q:=q) (a:=routeDistance p q+ε) (by
    unfold ε; linarith only [h])
  obtain ⟨b,hb,hb'⟩ := exists_route_lt (p:=q) (q:=r) (a:=routeDistance q r+ε) (by
    unfold ε; linarith only [h])
  have ht := routeDistance_le (Route.join ha hb)
  dsimp [ε] at ha' hb'
  linarith only [ha',hb',ht]

def realNormalize (x : RealPosition) (s : Sheet n) : Sheet n := by
  classical
  exact fun j => if x∈wormholeSet n j then false else s j

theorem realNormalize_idem (x : RealPosition) (s : Sheet n) :
    realNormalize x (realNormalize x s)=realNormalize x s := by
  funext j
  by_cases h : x∈wormholeSet n j <;> simp [realNormalize,h]

def Point (n : ℕ) := {p : RawPoint n // realNormalize p.1 p.2=p.2}

def pointRaw (p : Point n) : RawPoint n :=
  (show {p : RawPoint n // realNormalize p.1 p.2=p.2} from p).val

def pointAt (x : RealPosition) (s : Sheet n) : Point n :=
  ⟨(x,realNormalize x s),realNormalize_idem x s⟩

theorem pointRaw_normalized (p : Point n) :
    realNormalize (pointRaw p).1 (pointRaw p).2=(pointRaw p).2 :=
  (show {p : RawPoint n // realNormalize p.1 p.2=p.2} from p).property

lemma pointRaw_injective (n : ℕ) : Function.Injective (@pointRaw n) :=
  fun _ _ h => Subtype.ext h

theorem normalized_route (x : RealPosition) (s : Sheet n) :
    Route n (x,s) (pointRaw (pointAt x s)) 0 := by
  apply Route.switch
  intro j hj
  change s j=realNormalize x s j
  simp [realNormalize,hj]

theorem routeDistance_replace {p q p' q' : RawPoint n} (hp : Route n p p' 0) (hq : Route n q q' 0) :
    routeDistance p q=routeDistance p' q' := by
  have hp₁ := le_antisymm (routeDistance_le hp) (routeDistance_nonneg _ _)
  have hq₁ := le_antisymm (routeDistance_le hq) (routeDistance_nonneg _ _)
  have hp₂ : routeDistance p' p=0 := (routeDistance_comm _ _).trans hp₁
  have hq₂ : routeDistance q' q=0 := (routeDistance_comm _ _).trans hq₁
  have h₁ := routeDistance_triangle p p' q
  have h₂ := routeDistance_triangle p' q' q
  have h₃ := routeDistance_triangle p' p q'
  have h₄ := routeDistance_triangle p q q'
  linarith only [hp₁,hq₁,hp₂,hq₂,h₁,h₂,h₃,h₄]

theorem routeDistance_zero_normalized {p q : Point n}
    (h : routeDistance (pointRaw p) (pointRaw q)=0) : p=q := by
  let x := (pointRaw p).1
  let y := (pointRaw q).1
  have hxy : x=y := by
    apply Subtype.ext
    have hh := routeDistance_coordinate (pointRaw p) (pointRaw q)
    rw [h,abs_nonpos_iff] at hh
    exact sub_eq_zero.mp hh
  apply pointRaw_injective n
  apply Prod.ext hxy
  funext j
  by_contra hj
  have hno : x∉wormholeSet n j := by
    intro hw
    have h₁ := congrFun (pointRaw_normalized p) j
    have h₂ := congrFun (pointRaw_normalized q) j
    change realNormalize x (pointRaw p).2 j=(pointRaw p).2 j at h₁
    change realNormalize y (pointRaw q).2 j=(pointRaw q).2 j at h₂
    rw [← hxy] at h₂
    simp only [realNormalize,if_pos hw] at h₁ h₂
    exact hj (h₁.symm.trans h₂)
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image (wormholeSet n j) (fun t => |x.val-t.val|)
    (wormholeSet_finite n j) (wormholeSet_nonempty n j)
  have hpos : 0 < |x.val-z.val| := abs_pos.mpr fun he =>
    hno ((Subtype.ext (sub_eq_zero.mp he) : x=z).symm ▸ hz)
  have hh : |x.val-z.val|≤routeDistance (pointRaw p) (pointRaw q) := by
    apply routeDistance_lower
    intro a ha
    obtain ⟨w,hw,ha'⟩ := ha.changedBit_witness j hj
    exact (hmin w hw).trans ha'
  linarith only [hpos,hh,h]

/-- The shortest-path metric of the finite glued arclength intervals. -/
noncomputable instance pointMetricSpace (n : ℕ) : MetricSpace (Point n) where
  dist p q := routeDistance (pointRaw p) (pointRaw q)
  dist_self p := routeDistance_refl (pointRaw p)
  dist_comm p q := routeDistance_comm (pointRaw p) (pointRaw q)
  dist_triangle p q r := routeDistance_triangle (pointRaw p) (pointRaw q) (pointRaw r)
  eq_of_dist_eq_zero := routeDistance_zero_normalized

/-- Each raw sheet is an isometric copy of the unit interval in
the arclength metric, including at points on glued vertices. -/
theorem pointAt_isometry (s : Sheet n) : Isometry (fun x : RealPosition => pointAt x s) := by
  apply Isometry.of_dist_eq
  intro x y
  change routeDistance (pointRaw (pointAt x s)) (pointRaw (pointAt y s))=|x.val-y.val|
  rw [← routeDistance_replace (normalized_route x s) (normalized_route y s)]
  exact le_antisymm (routeDistance_le (Route.along x y s)) (routeDistance_coordinate (x,s) (y,s))

#print axioms routeDistance_zero_normalized
#print axioms pointAt_isometry

end
end SparseBranching
