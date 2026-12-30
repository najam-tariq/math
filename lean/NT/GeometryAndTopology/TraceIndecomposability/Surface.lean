import Mathlib

namespace FGTrace

/-- The once-punctured genus-two pants presentation after eliminating the
third cuff. The last two generators join the other two glued cuffs to the
basepoint on the first cuff. -/
abbrev SurfaceGroup := FreeGroup (Fin 4)

def cuffA : SurfaceGroup := FreeGroup.of 0
def cuffB : SurfaceGroup := FreeGroup.of 1
def cuffC : SurfaceGroup := (cuffA * cuffB)⁻¹
def seamB : SurfaceGroup := FreeGroup.of 2
def seamC : SurfaceGroup := FreeGroup.of 3

def puncture : SurfaceGroup :=
  (cuffA⁻¹ * (seamB * cuffB⁻¹ * seamB⁻¹) * (seamC * cuffC⁻¹ * seamC⁻¹))⁻¹

def witnessLoop : SurfaceGroup := cuffA * cuffA * cuffB⁻¹

theorem pants_relation : cuffA * cuffB * cuffC = 1 := by simp [cuffC]

def winds : SurfaceGroup →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd
    (if i = 0 then (1,0) else if i = 1 then (0,1) else (0,0)))

theorem winds_a : winds cuffA = Multiplicative.ofAdd (1,0) := by simp [winds,cuffA]
theorem winds_b : winds cuffB = Multiplicative.ofAdd (0,1) := by simp [winds,cuffB]
theorem winds_c : winds cuffC = Multiplicative.ofAdd (-1,-1) := by
  simp only [cuffC,map_inv,map_mul,winds_a,winds_b]
  rfl

theorem winds_witness : winds witnessLoop = Multiplicative.ofAdd (2,-1) := by
  simp only [witnessLoop,map_inv,map_mul,winds_a,winds_b]
  rfl

theorem winds_puncture : winds puncture = 1 := by
  unfold puncture
  simp only [map_inv,map_mul,winds_a,winds_b,winds_c]
  simp [mul_assoc, mul_comm]
  rfl

theorem winds_conjugate (w g : SurfaceGroup) : winds (g * w * g⁻¹) = winds w := by
  rw [map_mul,map_mul,map_inv]
  calc
    _ = (winds g * (winds g)⁻¹) * winds w := by ac_rfl
    _ = _ := by simp

def Peripheral (w : SurfaceGroup) : Prop :=
  ∃ (g : SurfaceGroup) (n : ℤ), w = g * puncture ^ n * g⁻¹

theorem peripheral_winds {w : SurfaceGroup} (h : Peripheral w) : winds w = 1 := by
  obtain ⟨g,n,rfl⟩ := h
  rw [winds_conjugate,map_zpow,winds_puncture,one_zpow]

theorem nonperipheral_witness :
    witnessLoop ≠ 1 ∧ ¬ Peripheral witnessLoop := by
  have hw : winds witnessLoop ≠ 1 := by rw [winds_witness]; decide
  exact ⟨fun h => hw (h ▸ map_one winds), fun h => hw (peripheral_winds h)⟩

theorem nonperipheral_cuffs :
    ¬ Peripheral cuffA ∧ ¬ Peripheral cuffB ∧ ¬ Peripheral cuffC := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have hh := peripheral_winds h
  · rw [winds_a] at hh
    exact (by decide : Multiplicative.ofAdd ((1,0) : ℤ × ℤ) ≠ 1) hh
  · rw [winds_b] at hh
    exact (by decide : Multiplicative.ofAdd ((0,1) : ℤ × ℤ) ≠ 1) hh
  · rw [winds_c] at hh
    exact (by decide : Multiplicative.ofAdd ((-1,-1) : ℤ × ℤ) ≠ 1) hh

/-- The van Kampen relations before eliminating the cuffs of the two
pieces. Each glued boundary is oppositely oriented. -/
structure Gluing (G : Type*) [Group G] where
  a : G
  b : G
  c : G
  d : G
  e : G
  f : G
  p : G
  s : G
  t : G
  pants : a*b*c=1
  glueA : d=a⁻¹
  glueB : e=s*b⁻¹*s⁻¹
  glueC : f=t*c⁻¹*t⁻¹
  other : d*e*f*p=1

def gluedSurface : Gluing SurfaceGroup where
  a := cuffA
  b := cuffB
  c := cuffC
  d := cuffA⁻¹
  e := seamB*cuffB⁻¹*seamB⁻¹
  f := seamC*cuffC⁻¹*seamC⁻¹
  p := puncture
  s := seamB
  t := seamC
  pants := pants_relation
  glueA := rfl
  glueB := rfl
  glueC := rfl
  other := by unfold puncture; exact mul_inv_cancel _

theorem Gluing.c_eq {G : Type*} [Group G] (D : Gluing G) : D.c = (D.a*D.b)⁻¹ :=
  eq_inv_of_mul_eq_one_right D.pants

theorem Gluing.p_eq {G : Type*} [Group G] (D : Gluing G) : D.p = (D.d*D.e*D.f)⁻¹ :=
  eq_inv_of_mul_eq_one_right D.other

def Gluing.lift {G : Type*} [Group G] (D : Gluing G) : SurfaceGroup →* G :=
  FreeGroup.lift fun i => if i = 0 then D.a else if i = 1 then D.b else if i = 2 then D.s else D.t

theorem Gluing.images {G : Type*} [Group G] (D : Gluing G) :
    D.lift cuffA = D.a ∧ D.lift cuffB = D.b ∧ D.lift cuffC = D.c ∧
    D.lift seamB = D.s ∧ D.lift seamC = D.t ∧
    D.lift gluedSurface.d = D.d ∧ D.lift gluedSurface.e = D.e ∧
    D.lift gluedSurface.f = D.f ∧ D.lift puncture = D.p := by
  have ha : D.lift cuffA = D.a := by simp [Gluing.lift,cuffA]
  have hb : D.lift cuffB = D.b := by simp [Gluing.lift,cuffB]
  have hs : D.lift seamB = D.s := by simp [Gluing.lift,seamB]
  have ht : D.lift seamC = D.t := by simp [Gluing.lift,seamC]
  have hc : D.lift cuffC = D.c := by rw [cuffC, map_inv, map_mul, ha, hb, D.c_eq]
  refine ⟨ha,hb,hc,hs,ht,?_,?_,?_,?_⟩
  · change D.lift (cuffA⁻¹)=D.d
    rw [map_inv, ha, D.glueA]
  · change D.lift (seamB*cuffB⁻¹*seamB⁻¹)=D.e
    simp [hs,hb,D.glueB]
  · change D.lift (seamC*cuffC⁻¹*seamC⁻¹)=D.f
    simp [ht,hc,D.glueC]
  · rw [D.p_eq, D.glueA, D.glueB, D.glueC]
    simp [puncture,ha,hb,hc,hs,ht]

theorem Gluing.lift_unique {G : Type*} [Group G] (D : Gluing G) (f : SurfaceGroup →* G)
    (ha : f cuffA=D.a) (hb : f cuffB=D.b) (hs : f seamB=D.s) (ht : f seamC=D.t) :
    f=D.lift := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact ha.trans D.images.1.symm
  · exact hb.trans D.images.2.1.symm
  · exact hs.trans D.images.2.2.2.1.symm
  · exact ht.trans D.images.2.2.2.2.1.symm

#print axioms Gluing.images

#print axioms nonperipheral_witness

end FGTrace
