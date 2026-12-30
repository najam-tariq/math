import NT.RepresentationTheory.PermutationPolytopes.PrimeSupportCount
import NT.RepresentationTheory.PermutationPolytopes.ProductCharacters
import NT.RepresentationTheory.PermutationPolytopes.OrbitFamilies
import NT.RepresentationTheory.PermutationPolytopes.CharacterRank

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (p : I → ℕ) [∀ i, NeZero (p i)]

def primeSelfDual : PrimeDual p ≃+ Dual (PrimeDual p) :=
  (AddEquiv.piCongrRight fun i =>
    ((AddChar.zmodAddEquiv (n:=p i)).prodCongr (AddChar.zmodAddEquiv (n:=p i))).trans
      prodCharacterEquiv).trans (piCharacterEquiv (fun i => ZMod (p i) × ZMod (p i)))

def primeActualBlock (b : I → Bool) : AddSubgroup (Dual (PrimeDual p)) :=
  (primeBlock p b).map (primeSelfDual p).toAddMonoidHom

abbrev PrimeAction := QuotientFamily (primeActualBlock p)

theorem primeAction_degree (hp : ∀ i, (p i).Prime) :
    Fintype.card (PrimeAction p)=Fintype.card (I → Bool)*(∏ i,p i) := by
  rw [family_degree]
  have hc (b : I → Bool) : Nat.card (primeActualBlock p b)=∏ i,p i := by
    rw [← primeBlock_card p hp b]
    exact (Nat.card_congr ((primeBlock p b).equivMapOfInjective
      (primeSelfDual p).toAddMonoidHom (primeSelfDual p).injective).toEquiv).symm
  simp_rw [hc]
  simp

theorem primeAction_support (v : PrimeDual p) :
    actionSupports (primeSelfDual p v) (PrimeAction p) ↔ primeAllowed p v := by
  rw [family_support,primeAllowed_iff_block]
  constructor
  · rintro ⟨i,w,hw,he⟩
    have hh := (primeSelfDual p).injective he
    exact ⟨i,hh ▸ hw⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,v,hi,rfl⟩

private theorem primeMark_nonzero [Nonempty I] (hp : ∀ i, (p i).Prime) :
    primeMark p (fun _ => false) ≠ 0 := by
  intro h
  let i : I := Classical.choice ‹Nonempty I›
  letI : Fact ((p i).Prime) := ⟨hp i⟩
  have he := congrArg (fun v : PrimeDual p => (v i).1) h
  exact one_ne_zero he

local instance : Fintype (Multiplicative (PrimeDual p)) := inferInstanceAs (Fintype (PrimeDual p))

theorem primeStable_degree_lower [Nonempty I] (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) {Y : Type*} [Fintype Y] [DecidableEq Y] [AddAction (PrimeDual p) Y]
    (h : StablyEquivalent (actionRepresentation (G:=PrimeDual p) (Y:=PrimeAction p) ℝ)
      (actionRepresentation (G:=PrimeDual p) (Y:=Y) ℝ)) :
    Fintype.card (I → Bool)*(∏ i,p i)≤Fintype.card Y := by
  classical
  let T (i : OrbitIndex (PrimeDual p) Y) := pulledOrbitSupport (primeSelfDual p) i
  have hY : Nonempty Y := by
    let v := primeMark p (fun _ => false)
    have hv : primeSelfDual p v≠0 := fun hz =>
      primeMark_nonzero p hp ((primeSelfDual p).injective (hz.trans (primeSelfDual p).map_zero.symm))
    have hm : primeAllowed p v :=
      (primeAllowed_iff_block p _).mpr ⟨fun _ => false,⟨fun _ => 1,rfl⟩⟩
    obtain ⟨y,_⟩ := (stable_actionSupports (G:=PrimeDual p) (Y:=PrimeAction p) (Z:=Y) h hv).mp ((primeAction_support p _).mpr hm)
    exact ⟨y⟩
  have hT (v : PrimeDual p) : primeAllowed p v ↔ ∃ j, v∈T j := by
    change primeAllowed p v ↔ ∃ j, primeSelfDual p v ∈ orbitSupport (Y:=Y) j
    rw [← actionSupports_iff_orbit]
    by_cases hv : v=0
    · subst v
      obtain ⟨y⟩ := hY
      exact ⟨fun _ => ⟨y,by simp⟩,fun _ i => Or.inl rfl⟩
    · have he : primeSelfDual p v≠0 := fun hh =>
        hv ((primeSelfDual p).injective (hh.trans (primeSelfDual p).map_zero.symm))
      exact (primeAction_support p v).symm.trans (stable_actionSupports (G:=PrimeDual p) (Y:=PrimeAction p) (Z:=Y) h he)
  rw [degree_sum_orbitSupports (G:=PrimeDual p) (Y:=Y)]
  have hlo := primeMarked_orbit_degree p hp hi T hT
  simpa only [T,pulledOrbitSupport_card] using hlo

theorem primeAction_degree_eq_product (hp : ∀ i, (p i).Prime) :
    Fintype.card (PrimeAction p)=∏ i, 2*p i := by
  rw [primeAction_degree p hp,Fintype.card_fun,Fintype.card_bool,Finset.prod_mul_distrib]
  simp

theorem primeAction_dimension_add_one :
    representationPolytopeDim (G:=PrimeDual p) (Y:=PrimeAction p)+1=∏ i, (2*p i-1) := by
  classical
  let e : {v : PrimeDual p // primeAllowed p v} ≃
      {χ : Dual (PrimeDual p) // actionSupports χ (PrimeAction p)} :=
    (primeSelfDual p).toEquiv.subtypeEquiv fun v => (primeAction_support p v).symm
  rw [representationPolytopeDim_add_one_eq_support_card,← Fintype.card_congr e,primeAllowed_card]

#print axioms primeAction_dimension_add_one
#print axioms primeAction_degree
#print axioms primeStable_degree_lower

end
end PermutationPolytope
