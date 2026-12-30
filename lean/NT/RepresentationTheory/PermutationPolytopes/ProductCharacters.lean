import NT.RepresentationTheory.PermutationPolytopes.CharacterDual

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def prodCharacter (p : Dual A × Dual B) : Dual (A×B) where
  toFun x := p.1 x.1*p.2 x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,AddChar.map_add_eq_mul]
    ac_rfl

theorem prodCharacter_injective : Function.Injective (prodCharacter (A:=A) (B:=B)) := by
  intro p q h
  apply Prod.ext
  · apply DFunLike.ext
    intro a
    simpa [prodCharacter] using DFunLike.congr_fun h (a,0)
  · apply DFunLike.ext
    intro b
    simpa [prodCharacter] using DFunLike.congr_fun h (0,b)

def prodCharacterEquiv [Fintype A] [Fintype B] : (Dual A × Dual B) ≃+ Dual (A×B) := by
  let f : Dual A × Dual B →+ Dual (A×B) :=
    { toFun := prodCharacter
      map_zero' := by ext <;> simp [prodCharacter]
      map_add' := by
        intro x y
        apply DFunLike.ext
        intro z
        change (x.1 z.1*y.1 z.1)*(x.2 z.2*y.2 z.2)=(x.1 z.1*x.2 z.2)*(y.1 z.1*y.2 z.2)
        ac_rfl }
  refine AddEquiv.ofBijective f ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨prodCharacter_injective,by simp [AddChar.card_eq,Fintype.card_prod]⟩

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (V : I → Type*) [∀ i, AddCommGroup (V i)]

def piCharacter (χ : ∀ i, Dual (V i)) : Dual (∀ i, V i) where
  toFun x := ∏ i, χ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    simp only [Pi.add_apply,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

theorem piCharacter_single (χ : ∀ i, Dual (V i)) (i : I) (x : V i) :
    piCharacter V χ (Pi.single i x)=χ i x := by
  change (∏ j, χ j ((Pi.single i x) j))=χ i x
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem piCharacter_injective : Function.Injective (piCharacter V) := by
  intro p q h
  funext i
  apply DFunLike.ext
  intro x
  simpa only [piCharacter_single] using DFunLike.congr_fun h (Pi.single i x)

def piCharacterEquiv [∀ i, Fintype (V i)] : (∀ i, Dual (V i)) ≃+ Dual (∀ i, V i) := by
  let f : (∀ i, Dual (V i)) →+ Dual (∀ i, V i) :=
    { toFun := piCharacter V
      map_zero' := by
        apply DFunLike.ext
        intro x
        change (∏ i, (0 : Dual (V i)) (x i))=(0 : Dual (∀ i,V i)) x
        simp
      map_add' := by
        intro x y
        apply DFunLike.ext
        intro z
        change (∏ i, x i (z i)*y i (z i))=(∏ i, x i (z i))*(∏ i, y i (z i))
        exact Finset.prod_mul_distrib }
  refine AddEquiv.ofBijective f ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨piCharacter_injective V,by simp only [Fintype.card_pi,AddChar.card_eq]⟩

def piZModDual (n : I → ℕ) [∀ i, NeZero (n i)] :
    (∀ i, ZMod (n i)) ≃+ Dual (∀ i, ZMod (n i)) :=
  (AddEquiv.piCongrRight fun i => AddChar.zmodAddEquiv (n:=n i)).trans
    (piCharacterEquiv (fun i => ZMod (n i)))

#print axioms prodCharacterEquiv
#print axioms piZModDual

end
end PermutationPolytope
