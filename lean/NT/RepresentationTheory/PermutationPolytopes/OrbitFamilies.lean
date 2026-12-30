import NT.RepresentationTheory.PermutationPolytopes.OrbitCharacters
import Mathlib.Data.Finite.Card

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

section ExistingAction

variable {Y : Type*} [Fintype Y] [AddAction G Y]

abbrev OrbitIndex (G Y : Type*) [AddGroup G] [AddAction G Y] :=
  Quotient (AddAction.orbitRel G Y)

instance : Fintype (OrbitIndex G Y) := Fintype.ofFinite _

def orbitSupport (i : OrbitIndex G Y) : AddSubgroup (Dual G) :=
  annihilator (AddAction.stabilizer G i.out)

theorem stabilizer_vadd_eq (a : G) (y : Y) :
    AddAction.stabilizer G (a+ᵥy)=AddAction.stabilizer G y := by
  ext g
  change g+ᵥ(a+ᵥy)=a+ᵥy ↔ g+ᵥy=y
  rw [← add_vadd,add_comm g a,add_vadd]
  constructor
  · intro h
    have hh := congrArg (fun x : Y => (-a)+ᵥx) h
    simpa [← add_vadd] using hh
  · exact congrArg (fun x : Y => a+ᵥx)

theorem actionSupports_iff_orbit (χ : Dual G) :
    actionSupports χ Y ↔ ∃ i : OrbitIndex G Y, χ ∈ orbitSupport i := by
  constructor
  · rintro ⟨y,hy⟩
    let i : OrbitIndex G Y := Quotient.mk _ y
    have h : (AddAction.orbitRel G Y) y i.out :=
      Quotient.exact (Quotient.out_eq i).symm
    obtain ⟨a,ha⟩ := h
    refine ⟨i,?_⟩
    unfold orbitSupport
    change a+ᵥi.out=y at ha
    rw [← ha,stabilizer_vadd_eq] at hy
    exact hy
  · rintro ⟨i,hi⟩
    exact ⟨i.out,hi⟩

theorem degree_sum_orbitSupports :
    Fintype.card Y=∑ i : OrbitIndex G Y, Nat.card (orbitSupport i) := by
  classical
  letI (i : OrbitIndex G Y) : Fintype (G ⧸ AddAction.stabilizer G i.out) := Fintype.ofFinite _
  have h := Fintype.card_congr (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G Y)
  rw [Fintype.card_sigma] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [orbitSupport,annihilator_card,Nat.card_eq_fintype_card]

/-- Pulling the supports through an explicit self-duality preserves both
their union and the exact sum of their cardinalities. -/
def pulledOrbitSupport {V : Type*} [AddCommGroup V] (ψ : V ≃+ Dual G)
    (i : OrbitIndex G Y) : AddSubgroup V :=
  (orbitSupport i).comap ψ.toAddMonoidHom

theorem pulledOrbitSupport_card {V : Type*} [AddCommGroup V]
    (ψ : V ≃+ Dual G) (i : OrbitIndex G Y) :
    Nat.card (pulledOrbitSupport ψ i)=Nat.card (orbitSupport i) := by
  let e : pulledOrbitSupport ψ i ≃ orbitSupport i :=
    { toFun := fun v => ⟨ψ v.val,v.property⟩
      invFun := fun χ => ⟨ψ.symm χ.val,by
        change ψ (ψ.symm χ.val) ∈ orbitSupport i
        simpa using χ.property⟩
      left_inv := fun v => Subtype.ext (ψ.symm_apply_apply v.val)
      right_inv := fun χ => Subtype.ext (ψ.apply_symm_apply χ.val) }
  exact Nat.card_congr e

end ExistingAction

section ConstructedAction

variable {J : Type*} (H : J → AddSubgroup (Dual G))

/-- One transitive orbit for each prescribed additive subgroup of
characters, realized as the regular quotient by its dual kernel. -/
abbrev QuotientFamily := Σ i : J, G ⧸ dualKernel (H i)

instance : AddAction G (QuotientFamily H) where
  vadd g w := ⟨w.1,(g : G ⧸ dualKernel (H w.1))+w.2⟩
  zero_vadd := by
    rintro ⟨i,w⟩
    change (⟨i,((0:G):G ⧸ dualKernel (H i))+w⟩ : QuotientFamily H)=⟨i,w⟩
    simp
  add_vadd := by
    intro a b
    rintro ⟨i,w⟩
    change (⟨i,((a+b:G):G ⧸ dualKernel (H i))+w⟩ : QuotientFamily H)=
      ⟨i,(a:G ⧸ dualKernel (H i))+((b:G ⧸ dualKernel (H i))+w)⟩
    simp [add_assoc]

theorem family_stabilizer (y : QuotientFamily H) :
    AddAction.stabilizer G y=dualKernel (H y.1) := by
  rcases y with ⟨i,w⟩
  ext g
  change (⟨i,(g : G ⧸ dualKernel (H i))+w⟩ : QuotientFamily H)=⟨i,w⟩ ↔ g∈dualKernel (H i)
  have h' : (⟨i,(g : G ⧸ dualKernel (H i))+w⟩ : QuotientFamily H)=⟨i,w⟩ ↔
      (g : G ⧸ dualKernel (H i))+w=w := by simp
  rw [h',add_eq_right,(QuotientAddGroup.eq_zero_iff g)]

theorem family_support (χ : Dual G) :
    actionSupports χ (QuotientFamily H) ↔ ∃ i, χ∈H i := by
  constructor
  · rintro ⟨y,hy⟩
    rw [family_stabilizer,annihilator_dualKernel] at hy
    exact ⟨y.1,hy⟩
  · rintro ⟨i,hi⟩
    refine ⟨⟨i,0⟩,?_⟩
    rw [family_stabilizer,annihilator_dualKernel]
    exact hi

instance [Fintype J] : Fintype (QuotientFamily H) := Fintype.ofFinite _

theorem family_degree [Fintype J] :
    Fintype.card (QuotientFamily H)=∑ i, Nat.card (H i) := by
  classical
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Σ i : J, G ⧸ dualKernel (H i)) = _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← annihilator_card,annihilator_dualKernel]

#print axioms degree_sum_orbitSupports
#print axioms family_support
#print axioms family_degree

end ConstructedAction
end
end PermutationPolytope
