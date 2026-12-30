import Mathlib

namespace KTSymplectic
open Finset

structure V4 (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq, Repr

abbrev Weight := V4 ℤ
abbrev Box := V4 ℕ

namespace V4
def map {R S : Type} (f : R → S) (x : V4 R) : V4 S :=
  ⟨f x.a,f x.b,f x.c,f x.d⟩
def zip {R S T : Type} (f : R → S → T) (x : V4 R) (y : V4 S) : V4 T :=
  ⟨f x.a y.a,f x.b y.b,f x.c y.c,f x.d y.d⟩
instance {R : Type} [Zero R] : Zero (V4 R) := ⟨⟨0,0,0,0⟩⟩
instance {R : Type} [Add R] : Add (V4 R) := ⟨zip (·+·)⟩
instance {R : Type} [Sub R] : Sub (V4 R) := ⟨zip (·-·)⟩

theorem ext4 {R : Type} {x y : V4 R}
    (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) (hd : x.d=y.d) : x=y := by
  cases x; cases y; simp_all

def get {R : Type} [Zero R] (x : V4 R) (i : Nat) : R := match i with
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d
  | _ => 0

def le {R : Type} [LE R] (x y : V4 R) : Prop :=
  x.a≤y.a ∧ x.b≤y.b ∧ x.c≤y.c ∧ x.d≤y.d
instance {R : Type} [LE R] : LE (V4 R) := ⟨le⟩
instance {R : Type} [LE R] [DecidableLE R] : DecidableLE (V4 R) :=
  fun x y => inferInstanceAs (Decidable (x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d))

def times {R : Type} [Mul R] (k : R) (x : V4 R) : V4 R := x.map (k*·)

theorem le_def {R : Type} [LE R] (x y : V4 R) :
    x ≤ y ↔ x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d := Iff.rfl

@[simp] theorem add_a {R : Type} [Add R] (x y : V4 R) : (x+y).a=x.a+y.a := rfl
@[simp] theorem add_b {R : Type} [Add R] (x y : V4 R) : (x+y).b=x.b+y.b := rfl
@[simp] theorem add_c {R : Type} [Add R] (x y : V4 R) : (x+y).c=x.c+y.c := rfl
@[simp] theorem add_d {R : Type} [Add R] (x y : V4 R) : (x+y).d=x.d+y.d := rfl
@[simp] theorem sub_a {R : Type} [Sub R] (x y : V4 R) : (x-y).a=x.a-y.a := rfl
@[simp] theorem sub_b {R : Type} [Sub R] (x y : V4 R) : (x-y).b=x.b-y.b := rfl
@[simp] theorem sub_c {R : Type} [Sub R] (x y : V4 R) : (x-y).c=x.c-y.c := rfl
@[simp] theorem sub_d {R : Type} [Sub R] (x y : V4 R) : (x-y).d=x.d-y.d := rfl
@[simp] theorem times_a {R : Type} [Mul R] (k : R) (x : V4 R) : (x.times k).a=k*x.a := rfl
@[simp] theorem times_b {R : Type} [Mul R] (k : R) (x : V4 R) : (x.times k).b=k*x.b := rfl
@[simp] theorem times_c {R : Type} [Mul R] (k : R) (x : V4 R) : (x.times k).c=k*x.c := rfl
@[simp] theorem times_d {R : Type} [Mul R] (k : R) (x : V4 R) : (x.times k).d=k*x.d := rfl
end V4

def rho : Weight := ⟨4,3,2,1⟩
def lambda : Weight := ⟨4,4,4,3⟩
def mu : Weight := ⟨4,2,1,1⟩
def nu : Weight := ⟨4,4,1,0⟩

def dominant (x : Weight) : Prop :=
  0≤x.d ∧ x.d≤x.c ∧ x.c≤x.b ∧ x.b≤x.a

/-- Prefix coordinates. The fourth prefix is twice the fourth root coordinate. -/
def prefixCoords (x : Weight) : Weight := ⟨x.a,x.a+x.b,x.a+x.b+x.c,x.a+x.b+x.c+x.d⟩

def extract (x : Weight) : Option Box :=
  let p := prefixCoords x
  if 0 ≤ p ∧ p.d % 2 = 0 then
    some ⟨p.a.toNat,p.b.toNat,p.c.toNat,p.d.toNat/2⟩ else none

def inversions (p : List Nat) : Nat :=
  match p with
  | [] => 0
  | a::q => (q.filter (· < a)).length+inversions q

def permutations4 : List (List Nat) := [
  [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1],
  [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2],
  [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
  [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0],
  [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1],
  [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]
def masks : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def signedPerm (p : List Nat) (n : Nat) (x : Weight) : Weight :=
  let entry := fun i => (if n.testBit i then -1 else 1)*x.get (p[i]?.getD 0)
  ⟨entry 0,entry 1,entry 2,entry 3⟩

def weylSign (p : List Nat) (n : Nat) : ℤ :=
  if (inversions p+(List.range 4 |>.filter (fun i => n.testBit i)).length)%2=0 then 1 else -1

def weylTerms : List (List Nat × Nat) :=
  permutations4.flatMap fun p => masks.map fun n => (p,n)

/-- The 12 nonsimple positive roots in ordinary simple-root coordinates. -/
def otherRoots : List Box := [
  ⟨2,2,2,1⟩, ⟨1,2,2,1⟩, ⟨1,1,2,1⟩, ⟨0,2,2,1⟩,
  ⟨1,1,1,1⟩, ⟨0,1,2,1⟩, ⟨0,1,1,1⟩, ⟨0,0,2,1⟩,
  ⟨0,0,1,1⟩, ⟨1,1,1,0⟩, ⟨1,1,0,0⟩, ⟨0,1,1,0⟩]

def total (r : Box) : ℕ := r.a+r.b+r.c+r.d

def copies (x r : Box) : ℕ :=
  let m := total x
  let q (a b : ℕ) := if b=0 then m else a/b
  min (q x.a r.a) (min (q x.b r.b) (min (q x.c r.c) (q x.d r.d)))

def partition : List Box → Box → ℕ
  | [], _ => 1
  | r::rs, x => ((List.range (copies x r+1)).map (fun k => partition rs (x-r.times k))).sum

def kostant (x : Weight) : ℤ := match extract x with
  | none => 0
  | some x => partition otherRoots x

def displacement (a : Weight) (w : List Nat × Nat) : Weight :=
  (a+rho) - signedPerm w.1 w.2 (a+rho)

/-- The coefficient calculation using the two Weyl numerators before
cancelling the denominator. No representation-dependent rank reduction. -/
def direct (a b c : Weight) : ℤ :=
  ((weylTerms.flatMap fun u => weylTerms.map fun v =>
    weylSign u.1 u.2*weylSign v.1 v.2*
      kostant ((a+b-c)-displacement a u-displacement b v))).sum

def clip (a : Weight) (D : Box) : List (Box × ℤ) :=
  weylTerms.filterMap fun w =>
    match extract (displacement a w) with
    | none => none
    | some d => if d ≤ D then some (d,weylSign w.1 w.2) else none

def evalBox (a b : Weight) (D : Box) : ℤ :=
  ((clip a D).flatMap fun u => (clip b D).map fun v =>
    if u.1+v.1 ≤ D then u.2*v.2*(partition otherRoots (D-u.1-v.1):ℤ) else 0).sum

end KTSymplectic
