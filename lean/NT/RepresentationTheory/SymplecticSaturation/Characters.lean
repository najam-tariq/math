import NT.RepresentationTheory.SymplecticSaturation.Partitions
import NT.RepresentationTheory.SymplecticSaturation.Weyl

namespace KTSymplectic
open Finset
noncomputable section
set_option maxHeartbeats 1100000

def weightMultiplicity (a : Weight) (x : Weight) : ℤ :=
  listSum weylTerms (fun w =>
    weylSign w.1 w.2 * kostant (signedPerm w.1 w.2 (a+rho)-rho-x))

def denominatorProductCoeff (a b : Weight) (z : Weight) : ℤ :=
  listSum weylTerms fun v =>
    weightMultiplicity a (z-signedPerm v.1 v.2 (b+rho))*weylSign v.1 v.2

theorem listSum_add {A : Type*} (L : List A) (f g : A→ℤ) :
    listSum L (fun a => f a+g a)=listSum L f+listSum L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change f a+g a+listSum L (fun a=>f a+g a)=(f a+listSum L f)+(g a+listSum L g)
    rw [ih]
    ring

theorem listSum_swap {A B : Type*} (L : List A) (R : List B) (f : A→B→ℤ) :
    listSum L (fun a => listSum R (f a)) =
      listSum R (fun b => listSum L (fun a => f a b)) := by
  induction L with
  | nil =>
    change 0=listSum R (fun _ => 0)
    simp [listSum]
  | cons a L ih =>
    change listSum R (f a)+listSum L (fun x=>listSum R (f x))=
       listSum R (fun b=>f a b+listSum L (fun x=>f x b))
    rw [ih,listSum_add]

theorem denominator_at_dominant (a b c : Weight) :
    denominatorProductCoeff a b (c+rho)=direct a b c := by
  unfold denominatorProductCoeff direct
  rw [listSum_pairs,listSum_swap]
  apply listSum_congr
  intro v _
  unfold weightMultiplicity
  have sum_mul (f : (List ℕ × ℕ) → ℤ) (r : ℤ) :
      listSum weylTerms f * r = listSum weylTerms (fun w => f w * r) := by
    exact (List.sum_map_mul_right _ _ _).symm
  rw [sum_mul]
  apply listSum_congr
  intro u _
  have E : signedPerm u.1 u.2 (a+rho)-rho-(c+rho-signedPerm v.1 v.2 (b+rho)) =
      a+b-c-displacement a u-displacement b v := by
    unfold displacement
    apply V4.ext4 <;> simp only [V4.add_a,V4.add_b,V4.add_c,V4.add_d,V4.sub_a,V4.sub_b,V4.sub_c,V4.sub_d] <;> ring
  rw [E]
  ring

abbrev Lattice := Fin 4 → ℤ
abbrev Character := AddMonoidAlgebra ℤ Lattice

def lattice (w : Weight) : Lattice := fun i => w.get i

theorem lattice_injective : Function.Injective lattice := by
  intro x y hx
  apply V4.ext4
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hx 2
  · exact congrFun hx 3

theorem lattice_sub (x y : Weight) : lattice (x-y)=lattice x + -lattice y := by
  funext i
  fin_cases i <;> simp [lattice,V4.get,sub_eq_add_neg]

def monomialTerm (a : Weight) (w : List Nat×Nat) : Character :=
  AddMonoidAlgebra.single (lattice (signedPerm w.1 w.2 (a+rho))) (weylSign w.1 w.2)

def alternant (a : Weight) : Character := (weylTerms.map (monomialTerm a)).sum

def charCoeff (f : Character) (a : Weight) : ℤ := f (lattice a)

def charCoeffHom (x : Weight) : Character →+ ℤ where
  toFun f := charCoeff f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem monomialTerm_coeff (a x : Weight) (w : List Nat×Nat) :
    charCoeff (monomialTerm a w) x =
      if signedPerm w.1 w.2 (a+rho)=x then weylSign w.1 w.2 else 0 := by
  classical
  unfold charCoeff monomialTerm
  simp only [AddMonoidAlgebra.single_apply,lattice_injective.eq_iff]

theorem alternant_coeff (a x : Weight) :
    charCoeff (alternant a) x=alternantCoeff a x := by
  change charCoeffHom x ((weylTerms.map (monomialTerm a)).sum) = _
  rw [(charCoeffHom x).map_list_sum,List.map_map]
  change listSum weylTerms (fun w => charCoeff (monomialTerm a w) x) = _
  exact listSum_congr _ (fun w _ => monomialTerm_coeff a x w)

theorem char_mul_alternant_coeff (F : Character) (b z : Weight) :
    charCoeff (F*alternant b) z =
      listSum weylTerms (fun v => charCoeff F (z-signedPerm v.1 v.2 (b+rho))*weylSign v.1 v.2) := by
  have H (L : List (List ℕ×ℕ)) :
      charCoeff (F*(L.map (monomialTerm b)).sum) z =
        listSum L (fun v => charCoeff F (z-signedPerm v.1 v.2 (b+rho))*weylSign v.1 v.2) := by
    induction L with
    | nil => rw [show (List.map (monomialTerm b) []).sum=0 from rfl,mul_zero]; rfl
    | cons w L ih =>
      change charCoeff (F*(monomialTerm b w+(L.map (monomialTerm b)).sum)) z =
        charCoeff F (z-signedPerm w.1 w.2 (b+rho))*weylSign w.1 w.2+
        listSum L (fun v => charCoeff F (z-signedPerm v.1 v.2 (b+rho))*weylSign v.1 v.2)
      rw [mul_add]
      change (charCoeff (F*monomialTerm b w) z)+
        (charCoeff (F*(L.map (monomialTerm b)).sum) z)=_
      rw [ih]
      congr 1
      unfold charCoeff monomialTerm
      rw [AddMonoidAlgebra.mul_single_apply,lattice_sub]
  exact H weylTerms

/-- Kostant's formula with the partition function stated as a cardinality
of actual weight-lattice decompositions. -/
def classicalWeightMultiplicity (a : Weight) (x : Weight) : ℤ :=
  listSum weylTerms fun w => weylSign w.1 w.2 *
    (Nat.card (WeightDecomposition (signedPerm w.1 w.2 (a+rho)-rho-x)) : ℤ)

theorem classicalWeightMultiplicity_eq (a x : Weight) :
    classicalWeightMultiplicity a x=weightMultiplicity a x := by
  unfold classicalWeightMultiplicity weightMultiplicity
  apply listSum_congr
  intro w _
  rw [kostant_is_card]

/-- Inputs of the classical character calculation. The Weyl and Kostant
formulas for complex type C give the three character identities here
with actual irreducible characters and tensor decomposition. -/
structure CharacterData (a b : Weight) where
  ch : Weight → Character
  mult : Weight →₀ ℤ
  dominant_support : ∀ d∈mult.support, dominant d
  weyl : ∀ d, dominant d → ch d*alternant 0=alternant d
  kostant_formula : ∀ x, charCoeff (ch a) x=classicalWeightMultiplicity a x
  tensor : ch a*ch b=∑ d ∈ mult.support, (mult d) • ch d

theorem CharacterData.tensor_alternant {a b : Weight} (S : CharacterData a b) (hb : dominant b) :
    S.ch a*alternant b = ∑ d ∈ S.mult.support, (S.mult d) • alternant d := by
  rw [←S.weyl b hb,←mul_assoc,S.tensor,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [smul_mul_assoc,S.weyl d (S.dominant_support d hd)]

theorem CharacterData.highest (a b c : Weight) (S : CharacterData a b) (hb : dominant b) (hc : dominant c) :
    S.mult c=direct a b c := by
  have H := congrArg (fun f : Character => charCoeff f (c+rho)) (S.tensor_alternant hb)
  dsimp only at H
  rw [char_mul_alternant_coeff] at H
  simp only [S.kostant_formula,classicalWeightMultiplicity_eq] at H
  change denominatorProductCoeff a b (c+rho) =
    charCoeff (∑ d ∈ S.mult.support, (S.mult d) • alternant d) (c+rho) at H
  rw [denominator_at_dominant] at H
  change direct a b c =
    charCoeffHom (c+rho) (∑ d ∈ S.mult.support, (S.mult d) • alternant d) at H
  rw [map_sum] at H
  have hEval : (∑ d ∈ S.mult.support, charCoeffHom (c+rho) ((S.mult d) • alternant d)) =
      S.mult c := by
    calc
      _ = ∑ d ∈ S.mult.support, if d=c then S.mult c else 0 := by
        apply sum_congr rfl
        intro d hd
        have hmul : charCoeffHom (c+rho) ((S.mult d) • alternant d) =
            (S.mult d)*alternantCoeff d (c+rho) := by
          change (S.mult d) * charCoeff (alternant d) (c+rho)=_
          rw [alternant_coeff]
        rw [hmul,alternant_dominant d c (S.dominant_support d hd) hc]
        by_cases he : d=c
        · subst d; simp
        · simp [he]
      _ = _ := by
        classical
        rw [sum_ite_eq']
        by_cases h : c∈S.mult.support
        · simp [h]
        · simp [h,Finsupp.notMem_support_iff.mp h]
  exact (H.trans hEval).symm

#print axioms CharacterData.highest
end
end KTSymplectic
