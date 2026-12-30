import Mathlib

namespace FGEnds

def conjugate {G : Type*} [Group G] (g x : G) : G := g*x*g⁻¹

theorem conjugate_mul {G : Type*} [Group G] (g x y : G) :
    conjugate g (x*y) = conjugate g x * conjugate g y := by unfold conjugate; group

theorem conjugate_inv {G : Type*} [Group G] (g x : G) :
    conjugate g x⁻¹ = (conjugate g x)⁻¹ := by unfold conjugate; group

@[simp] theorem conjugate_one {G : Type*} [Group G] (g : G) : conjugate g 1 = 1 := by
  simp [conjugate]

@[simp] theorem one_conjugate {G : Type*} [Group G] (x : G) : conjugate 1 x = x := by
  simp [conjugate]

theorem conjugate_comp {G : Type*} [Group G] (g h x : G) :
    conjugate g (conjugate h x) = conjugate (g*h) x := by unfold conjugate; group

def stamp {G : Type*} [Group G] (a b : G) := a*b*a⁻¹*b⁻¹

def boundary {G : Type*} [Group G] (x : Fin 4 → G) := stamp (x 0) (x 1) * stamp (x 2) (x 3)

theorem stamp_conjugate {G : Type*} [Group G] (g a b : G) :
    stamp (conjugate g a) (conjugate g b) = conjugate g (stamp a b) := by
  unfold stamp conjugate
  group

theorem boundary_conjugate {G : Type*} [Group G] (g : G) (x : Fin 4 → G) :
    boundary (fun i => conjugate g (x i)) = conjugate g (boundary x) := by
  simp only [boundary, stamp_conjugate, conjugate_mul]

abbrev Gen (P : Type*) := Option (P × Fin 4)

def relWord {P : Type*} (p : P) : FreeGroup (Gen P) :=
  boundary (fun i => FreeGroup.of (some (p,i))) * (FreeGroup.of none)⁻¹

def rels (P : Type*) : Set (FreeGroup (Gen P)) := Set.range relWord

abbrev BookGroup (P : Type*) := PresentedGroup (rels P)

def generator {P : Type*} (i : Gen P) : BookGroup P := PresentedGroup.of i

theorem generator_relation {P : Type*} (p : P) :
    boundary (fun i => generator (some (p,i))) = (generator none : BookGroup P) := by
  have h := PresentedGroup.one_of_mem (rels := rels P) (Set.mem_range_self p)
  change PresentedGroup.mk (rels P) (relWord p) = 1 at h
  have hh : boundary (fun i => generator (some (p,i))) * (generator none)⁻¹ =
      (1 : BookGroup P) := by
    simpa only [relWord,boundary,stamp,generator,PresentedGroup.of,map_mul,map_inv] using h
  exact mul_inv_eq_one.mp hh

/-- Marked generator tuples with the actual common binding relation. -/
def Relations {P G : Type*} [Group G] (r : Gen P → G) : Prop :=
  ∀ p, boundary (fun i => r (some (p,i))) = r none

abbrev Rep (P G : Type*) [Group G] := {r : Gen P → G // Relations r}

namespace Rep

def make {P G : Type*} [Group G] (c : G) (x : P → Fin 4 → G)
    (h : ∀ p, boundary (x p) = c) : Rep P G :=
  ⟨fun i => match i with | none => c | some (p,j) => x p j,h⟩

def trivial (P G : Type*) [Group G] : Rep P G :=
  make 1 (fun _ _ => 1) (by simp [boundary,stamp])

def eval {P G : Type*} [Group G] (r : Rep P G) : BookGroup P →* G :=
  PresentedGroup.toGroup (f := r.val) (by
    rintro _ ⟨p,rfl⟩
    simp only [relWord,boundary,stamp,map_mul,map_inv,FreeGroup.lift_apply_of]
    change boundary (fun i => r.val (some (p,i))) * (r.val none)⁻¹ = 1
    rw [r.property p,mul_inv_cancel])

@[simp] theorem eval_generator {P G : Type*} [Group G] (r : Rep P G) (i : Gen P) :
    r.eval (generator i) = r.val i := PresentedGroup.toGroup.of _

def fromHom {P G : Type*} [Group G] (r : BookGroup P →* G) : Rep P G :=
  ⟨fun i => r (generator i),fun p => by
    simpa only [boundary,stamp,map_mul,map_inv] using congrArg r (generator_relation p)⟩

@[simp] theorem eval_fromHom {P G : Type*} [Group G] (r : BookGroup P →* G) :
    (fromHom r).eval = r := by
  apply PresentedGroup.ext
  intro i
  exact eval_generator _ _

@[simp] theorem fromHom_eval {P G : Type*} [Group G] (r : Rep P G) :
    fromHom r.eval = r := by
  apply Subtype.ext
  funext i
  exact eval_generator _ _

def conjugated {P G : Type*} [Group G] (g : G) (r : Rep P G) : Rep P G :=
  ⟨fun i => conjugate g (r.val i),fun p => by rw [boundary_conjugate,r.property p]⟩

@[simp] theorem eval_conjugated {P G : Type*} [Group G]
    (g : G) (r : Rep P G) (w : BookGroup P) :
    (r.conjugated g).eval w = conjugate g (r.eval w) := by
  let c : G →* G := ⟨⟨conjugate g,conjugate_one g⟩,conjugate_mul g⟩
  have h : (r.conjugated g).eval = c.comp r.eval := by
    apply PresentedGroup.ext
    intro i
    change (r.conjugated g).eval (generator i) = c (r.eval (generator i))
    rw [eval_generator]
    change conjugate g (r.val i) = conjugate g (r.eval (generator i))
    rw [eval_generator]
  exact congrFun (congrArg DFunLike.coe h) w

def post {P G H : Type*} [Group G] [Group H] (φ : G →* H) (r : Rep P G) : Rep P H :=
  ⟨φ ∘ r.val,fun p => by
    simpa only [boundary,stamp,map_mul,map_inv,Function.comp_apply] using congrArg φ (r.property p)⟩

@[simp] theorem eval_post {P G H : Type*} [Group G] [Group H]
    (φ : G →* H) (r : Rep P G) : (r.post φ).eval = φ.comp r.eval := by
  apply PresentedGroup.ext
  intro i
  change (r.post φ).eval (generator i) = φ (r.eval (generator i))
  simp [post]

def pair {P G H : Type*} [Group G] [Group H] (r : Rep P G) (s : Rep P H) : Rep P (G × H) :=
  ⟨fun i => (r.val i,s.val i),fun p => Prod.ext (r.property p) (s.property p)⟩

@[simp] theorem eval_pair {P G H : Type*} [Group G] [Group H]
    (r : Rep P G) (s : Rep P H) : (r.pair s).eval = r.eval.prod s.eval := by
  apply PresentedGroup.ext
  intro i
  change (r.pair s).eval (generator i) = (r.eval (generator i),s.eval (generator i))
  simp [pair]

def pull {P Q G : Type*} [Group G] (k : P → Q) (r : Rep Q G) : Rep P G :=
  ⟨fun g => r.val (g.map (fun q : P × Fin 4 => (k q.1,q.2))),fun p => r.property (k p)⟩

theorem pull_pair {P Q G H : Type*} [Group G] [Group H] (k : P → Q)
    (a : Rep Q G) (b : Rep Q H) : (a.pair b).pull k = (a.pull k).pair (b.pull k) := rfl

theorem pull_conjugated {P Q G : Type*} [Group G] (k : P → Q)
    (r : Rep Q G) (g : G) : (r.conjugated g).pull k = (r.pull k).conjugated g := rfl

end Rep

def pageMap {P Q : Type*} (k : P → Q) : BookGroup P →* BookGroup Q :=
  ((Rep.fromHom (MonoidHom.id (BookGroup Q))).pull k).eval

@[simp] theorem pageMap_generator {P Q : Type*} (k : P → Q) (i : Gen P) :
    pageMap k (generator i) = generator (i.map (fun (p,j) => (k p,j))) := by
  simp [pageMap,Rep.pull,Rep.fromHom]

theorem pageMap_comp {P Q R : Type*} (k : P → Q) (l : Q → R) :
    (pageMap l).comp (pageMap k) = pageMap (l ∘ k) := by
  apply PresentedGroup.ext
  intro i
  change pageMap l (pageMap k (generator i)) = pageMap (l ∘ k) (generator i)
  cases i <;> simp

theorem pageMap_id (P : Type*) : pageMap (id : P → P) = MonoidHom.id (BookGroup P) := by
  apply PresentedGroup.ext
  intro i
  change pageMap id (generator i) = generator i
  cases i <;> simp

theorem eval_pull {P Q G : Type*} [Group G] (k : P → Q) (r : Rep Q G) :
    (r.pull k).eval = r.eval.comp (pageMap k) := by
  apply PresentedGroup.ext
  intro i
  change (r.pull k).eval (generator i) = r.eval (pageMap k (generator i))
  simp [Rep.pull]

abbrev Page := Fin 4
abbrev End := Fin 4

def adjacent (e : End) : Bool → Page := fun b => if b then e+1 else e

def retract (e : End) (p : Page) : Bool := decide (p=e+1)

theorem retract_adjacent (e : End) (b : Bool) : retract e (adjacent e b) = b := by
  have h : ∀ i : End, i ≠ i+1 := by decide +kernel
  cases b <;> simp [retract,adjacent,h]

/-- Each marked end group embeds: collapse every other page onto the
first of the two retained pages, keeping the common binding fixed. -/
theorem end_incompressible (e : End) : Function.Injective (pageMap (adjacent e)) := by
  have hcomp : retract e ∘ adjacent e = id := funext (retract_adjacent e)
  have h : (pageMap (retract e)).comp (pageMap (adjacent e)) = MonoidHom.id _ := by
    rw [pageMap_comp,hcomp,pageMap_id]
  intro a b he
  exact (congrFun (congrArg DFunLike.coe h) a).symm.trans
    ((congrArg (pageMap (retract e)) he).trans (congrFun (congrArg DFunLike.coe h) b))

#print axioms end_incompressible

end FGEnds
