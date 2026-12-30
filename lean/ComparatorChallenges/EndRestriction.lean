/- Frozen reference for family 023. Keep separate from the candidate import graph. -/
import NT.Shared.EndRepresentations.Examples

open Set Topology
open scoped unitInterval

namespace FGEnds
open Rep

noncomputable section

def uniform (x : Fin 4 → PS) : Rep Page PS :=
  Rep.make (boundary x) (fun _ => x) (fun _ => rfl)

def rotated (x : Fin 4 → PS) (r : Page → PS) (h : ∀ j, Commute (r j) (boundary x)) :
    Rep Page PS :=
  Rep.make (boundary x) (fun j i => conjugate (r j) (x i)) (by
    intro j
    rw [boundary_conjugate,conjugate,(h j).eq,mul_assoc,mul_inv_cancel,mul_one])

theorem uniform_continuous : Continuous uniform := by
  apply continuous_of_coord
  intro i
  cases i with
  | none =>
    change Continuous (fun x : Fin 4 → PS => boundary x)
    unfold boundary stamp
    fun_prop
  | some qi => exact continuous_apply qi.2

@[simp] theorem uniform_trivial : uniform (fun _ => 1) = Rep.trivial Page PS := by
  apply Subtype.ext
  funext i
  cases i <;> simp [uniform,Rep.trivial,Rep.make,boundary,stamp]

theorem uniform_joined (x : Fin 4 → PS) : Joined (Rep.trivial Page PS) (uniform x) := by
  let p (i : Fin 4) := Classical.choice (joined_PS (x i))
  let q : Path (fun _ : Fin 4 => (1 : PS)) x :=
    ⟨⟨fun t i => p i t,continuous_pi fun i => (p i).continuous⟩,
      funext fun i => (p i).source,funext fun i => (p i).target⟩
  exact ⟨by simpa only [uniform_trivial] using q.map uniform_continuous⟩

theorem rotation_joined (x : Fin 4 → PS) (r : Page → PS) (h : ∀ j, Commute (r j) (boundary x))
    (p : ∀ j, Path 1 (r j)) (hp : ∀ j t, Commute (p j t) (boundary x)) :
    Joined (uniform x) (rotated x r h) := by
  let f (t : I) : Rep Page PS := rotated x (fun j => p j t) (fun j => hp j t)
  have hf : Continuous f := by
    apply continuous_of_coord
    intro i
    cases i with
    | none => exact continuous_const
    | some q =>
      change Continuous (fun t : I => conjugate (p q.1 t) (x q.2))
      exact ((p q.1).continuous.mul continuous_const).mul (p q.1).continuous.inv
  have hs : f 0 = uniform x := by
    apply Subtype.ext
    funext i
    cases i with
    | none => rfl
    | some q =>
      change conjugate (p q.1 0) (x q.2) = x q.2
      rw [(p q.1).source,one_conjugate]
  have ht : f 1 = rotated x r h := by
    apply Subtype.ext
    funext i
    cases i with
    | none => rfl
    | some q =>
      change conjugate (p q.1 1) (x q.2) = conjugate (r q.1) (x q.2)
      rw [(p q.1).target]
  exact ⟨⟨⟨f,hf⟩,hs,ht⟩⟩

/-- The three classical inputs: the equal-page convex-cocompact book
holonomy, openness in its first factor, and the ordinary quasifuchsian
paths from positive Fuchsian representations on the marked ends.
The group of each end and its inclusion are the checked BookGroup data. -/
structure GeometricBook where
  pageHolonomy : Fin 4 → PS
  rotation : Page → PS
  central : ∀ j, Commute (rotation j) (boundary pageHolonomy)
  rotationPath : ∀ j, Path 1 (rotation j)
  rotationCommutes : ∀ j t, Commute (rotationPath j t) (boundary pageHolonomy)
  openBook : rotated pageHolonomy rotation central ∈ stableDF Page PS
  positiveEnd : End → Rep Bool PS
  endPath : ∀ e, JoinedIn (stableDF Bool PS) (positiveEnd e)
    ((rotated pageHolonomy rotation central).pull (adjacent e))

def GeometricBook.holonomy (B : GeometricBook) : Rep Page PS :=
  rotated B.pageHolonomy B.rotation B.central

theorem GeometricBook.holonomy_joined (B : GeometricBook) :
    Joined (Rep.trivial Page PS) B.holonomy := by
  obtain ⟨p⟩ := uniform_joined B.pageHolonomy
  obtain ⟨q⟩ := rotation_joined B.pageHolonomy B.rotation B.central B.rotationPath B.rotationCommutes
  exact ⟨p.trans q⟩

theorem GeometricBook.joinedToWitness (B : GeometricBook) (s : ℂ) :
    Joined B.holonomy (witness s) := by
  obtain ⟨p⟩ := B.holonomy_joined
  obtain ⟨q⟩ := joined_witness s
  exact ⟨p.symm.trans q⟩

/-- The principal map for the product is diagonal. -/
def GeometricBook.source (B : GeometricBook) : Set (ConjClass Page (PS × PS)) :=
  deformation (cls (B.holonomy.pair B.holonomy))

def GeometricBook.target (B : GeometricBook) (e : End) :
    Set (ConjClass Bool (PS × PS)) :=
  deformation (cls ((B.positiveEnd e).pair (B.positiveEnd e)))

variable [LocPathConnectedSpace (Rep Page (PS × PS))]
variable [LocPathConnectedSpace (Rep Bool (PS × PS))]

omit [LocPathConnectedSpace (Rep Bool (PS × PS))] in
theorem GeometricBook.source_member (B : GeometricBook) (s : ℂ) :
    cls (B.holonomy.pair (witness s)) ∈ B.source :=
  deformation_of_open_path (pair_joined B.openBook (B.joinedToWitness s))

omit [LocPathConnectedSpace (Rep Page (PS × PS))] in
theorem GeometricBook.target_member (B : GeometricBook) (s : ℂ) (e : End) :
    restrictClass (adjacent e) (cls (B.holonomy.pair (witness s))) ∈ B.target e := by
  obtain ⟨p⟩ := B.joinedToWitness s
  let j : Joined (B.holonomy.pull (adjacent e)) ((witness s).pull (adjacent e)) :=
    ⟨p.map (continuous_pull (adjacent e))⟩
  have hdiag := diagonal_joined (B.endPath e)
  have hf := pair_joined (B.endPath e).target_mem j
  rw [restrictClass_cls,pull_pair]
  exact deformation_of_open_path (hdiag.trans hf)

theorem end_restriction_counterexample (B : GeometricBook) :
    ∃ a b : ConjClass Page (PS × PS),
      a ∈ B.source ∧ b ∈ B.source ∧ a ≠ b ∧
        ∀ e : End, restrictClass (adjacent e) a ∈ B.target e ∧
          restrictClass (adjacent e) b ∈ B.target e ∧
          restrictClass (adjacent e) a = restrictClass (adjacent e) b := by
  refine ⟨cls (B.holonomy.pair (witness 1)),cls (B.holonomy.pair (witness 2)),
    B.source_member 1,B.source_member 2,?_ ,?_⟩
  · exact fun h => product_witnesses_distinct _ (cls_eq.mp h)
  · intro e
    exact ⟨B.target_member 1 e,B.target_member 2 e,product_ends_agree B.holonomy e 1 2⟩

/-- The two points lie on a continuous family whose four restrictions
are constant and lie in the indicated target interiors. -/
theorem GeometricBook.fixed_end_family (B : GeometricBook) :
    let f := fun s : ℂ => cls (B.holonomy.pair (witness s))
    Continuous f ∧
    (∀ s, f s ∈ B.source) ∧
    (∀ s e, restrictClass (adjacent e) (f s) ∈ B.target e ∧
      restrictClass (adjacent e) (f s) = restrictClass (adjacent e) (f 1)) ∧
    f 1 ≠ f 2 := by
  dsimp only
  refine ⟨continuous_cls.comp (continuous_pair.comp (continuous_const.prodMk continuous_witness)),
    B.source_member,fun s e => ⟨B.target_member s e,product_ends_agree B.holonomy e s 1⟩,?_⟩
  exact fun h => product_witnesses_distinct _ (cls_eq.mp h)

def EndRestrictionInjective (B : GeometricBook) : Prop :=
  Set.InjOn (fun a : ConjClass Page (PS × PS) =>
    fun e : End => restrictClass (adjacent e) a) B.source

theorem not_end_restriction_injective (B : GeometricBook) : ¬ EndRestrictionInjective B := by
  intro h
  obtain ⟨a,b,ha,hb,hne,he⟩ := end_restriction_counterexample B
  exact hne (h ha hb (funext fun e => (he e).2.2))

#print axioms GeometricBook.fixed_end_family
#print axioms end_restriction_counterexample
#print axioms not_end_restriction_injective

end
end FGEnds
