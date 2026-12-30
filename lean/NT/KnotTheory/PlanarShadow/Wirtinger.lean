import NT.KnotTheory.PlanarShadow.Diagram

namespace Kauffman

/-- A diagram with n underpasses has n arcs, or one arc when
there are no crossings. -/
abbrev ArcsFor (n : ℕ) := Fin (max n 1)

private instance (n : ℕ) : NeZero (max n 1) := ⟨by omega⟩

structure WirtingerRow (n : ℕ) where
  positive : Bool
  incoming : ArcsFor n
  overArc : ArcsFor n
  outgoing : ArcsFor n
  deriving DecidableEq, Repr

abbrev Arc := ArcsFor 8
abbrev Row := WirtingerRow 8

/-- At an overpass the current arc continues; it changes after an underpass. -/
def arcVisits {n : ℕ} : List Visit → ArcsFor n → List (Visit × ArcsFor n)
  | [], _ => []
  | v :: vs, i =>
    (v,i) :: arcVisits vs (if v.isOver then i else finRotate (max n 1) i)

def basedVisits : List Visit := diagramVisits.drop 3 ++ diagramVisits.take 3

/-- The Wirtinger rows of any based one-component Gauss diagram.
The arc at the basepoint is numbered zero. -/
def rowsFor (n : ℕ) (vs : List Visit) : List (WirtingerRow n) :=
  let start : ArcsFor n := ⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  let av := arcVisits (n:=n) vs start
  av.filterMap fun (v,i) =>
    if v.isOver then none else
      (av.find? fun (w,_) => w.isOver && w.label == v.label).map fun (_,o) =>
        ⟨v.positive, i, o, finRotate (max n 1) i⟩

def rows : List Row := rowsFor 8 basedVisits

theorem basedVisits_checks :
    (basedVisits.filter fun v => !v.isOver).length = 8 ∧
    ∀ j : Fin 8, (basedVisits.find? fun v => v.label == j.val).any Visit.isOver := by decide

def WirtingerRow.word {n : ℕ} (r : WirtingerRow n) : FreeGroup (ArcsFor n) :=
  let g := FreeGroup.of r.overArc
  let h := FreeGroup.of r.incoming
  if r.positive then g * h * g⁻¹ else g⁻¹ * h * g

def WirtingerRow.relator {n : ℕ} (r : WirtingerRow n) : FreeGroup (ArcsFor n) :=
  r.word * (FreeGroup.of r.outgoing)⁻¹

def relatorsFor (n : ℕ) (vs : List Visit) : Set (FreeGroup (ArcsFor n)) :=
  {x | ∃ r ∈ rowsFor n vs, x = r.relator}

abbrev WirtingerGroupFor (n : ℕ) (vs : List Visit) := PresentedGroup (relatorsFor n vs)

def rels : Set (FreeGroup Arc) := relatorsFor 8 basedVisits
abbrev KnotGroup := WirtingerGroupFor 8 basedVisits

def meridian (i : Arc) : KnotGroup := PresentedGroup.of i

theorem row_relation {r : Row} (hr : r ∈ rows) :
    meridian r.outgoing =
      if r.positive then meridian r.overArc * meridian r.incoming * (meridian r.overArc)⁻¹
      else (meridian r.overArc)⁻¹ * meridian r.incoming * meridian r.overArc := by
  have he := (PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := rels) (x := r.word) (y := FreeGroup.of r.outgoing)
    ⟨r, hr, rfl⟩).symm
  cases hs : r.positive <;> simpa [WirtingerRow.word, hs, meridian, PresentedGroup.of] using he

theorem row_data : rows =
    [⟨false,0,0,1⟩, ⟨true,1,0,2⟩, ⟨true,2,0,3⟩, ⟨false,3,1,4⟩,
     ⟨true,4,0,5⟩, ⟨true,5,2,6⟩, ⟨true,6,0,7⟩, ⟨false,7,3,0⟩] := by decide

theorem meridians_equal (i : Arc) : meridian i = meridian 0 := by
  have eq_of_row {s : Bool} {a b c : Arc} (h : WirtingerRow.mk s a b c ∈ rows)
      (ha : meridian a = meridian 0) (hb : meridian b = meridian 0) :
      meridian c = meridian 0 := by
    cases s <;> simpa [ha, hb, mul_assoc] using row_relation h
  have h₁ := eq_of_row (s := false) (a := 0) (b := 0) (c := 1) (by decide) rfl rfl
  have h₂ := eq_of_row (s := true) (a := 1) (b := 0) (c := 2) (by decide) h₁ rfl
  have h₃ := eq_of_row (s := true) (a := 2) (b := 0) (c := 3) (by decide) h₂ rfl
  have h₄ := eq_of_row (s := false) (a := 3) (b := 1) (c := 4) (by decide) h₃ h₁
  have h₅ := eq_of_row (s := true) (a := 4) (b := 0) (c := 5) (by decide) h₄ rfl
  have h₆ := eq_of_row (s := true) (a := 5) (b := 2) (c := 6) (by decide) h₅ h₂
  have h₇ := eq_of_row (s := true) (a := 6) (b := 0) (c := 7) (by decide) h₆ rfl
  fin_cases i <;> first | rfl | assumption

def degreeHom : KnotGroup →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro _ ⟨r, _, rfl⟩
    cases hs : r.positive <;> simp [WirtingerRow.relator, WirtingerRow.word, hs, mul_assoc])

def powers : Multiplicative ℤ →* KnotGroup where
  toFun z := meridian 0 ^ (Multiplicative.toAdd z)
  map_one' := by change meridian 0 ^ (0 : ℤ) = 1; simp
  map_mul' x y := by
    change meridian 0 ^ (x.toAdd + y.toAdd) = meridian 0 ^ x.toAdd * meridian 0 ^ y.toAdd
    exact zpow_add _ _ _

theorem powers_comp_degree : powers.comp degreeHom = MonoidHom.id KnotGroup := by
  apply PresentedGroup.ext
  intro i
  change powers (degreeHom (meridian i)) = meridian i
  rw [meridians_equal i]
  change powers (PresentedGroup.toGroup _ (PresentedGroup.of (0 : Arc))) = meridian 0
  rw [PresentedGroup.toGroup.of]
  change meridian 0 ^ (1 : ℤ) = meridian 0
  simp

theorem degree_comp_powers : degreeHom.comp powers = MonoidHom.id (Multiplicative ℤ) := by
  apply MonoidHom.ext
  intro z
  change degreeHom (meridian 0 ^ (Multiplicative.toAdd z)) = z
  rw [map_zpow]
  change (PresentedGroup.toGroup _ (PresentedGroup.of (0 : Arc))) ^ _ = z
  rw [PresentedGroup.toGroup.of]
  exact Multiplicative.toAdd.injective (by simp)

def wirtinger_infinite_cyclic : KnotGroup ≃* Multiplicative ℤ :=
  { degreeHom with
    invFun := powers
    left_inv := congrFun (congrArg DFunLike.coe powers_comp_degree)
    right_inv := congrFun (congrArg DFunLike.coe degree_comp_powers) }

#print axioms wirtinger_infinite_cyclic

end Kauffman
