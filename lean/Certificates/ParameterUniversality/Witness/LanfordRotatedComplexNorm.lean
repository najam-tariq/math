import Witness.LanfordComplexPair

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- The real pair with the norm obtained by taking
the supremum over unit complex rotations. -/
def RotatedJetPair (X : Type*) := X×X

namespace RotatedJetPair

variable {X : Type*}

def asPair (x : RotatedJetPair X) : X×X := x
def ofPair (x : X×X) : RotatedJetPair X := x

theorem asPair_injective : Function.Injective (asPair (X:=X)) := fun _ _ h => h
theorem ofPair_surjective : Function.Surjective (ofPair (X:=X)) := fun x => ⟨asPair x,rfl⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : AddCommGroup (RotatedJetPair X) := inferInstanceAs (AddCommGroup (X×X))

instance : Module ℂ (RotatedJetPair X) where
  smul z x := ofPair (complexPairScale z (asPair x))
  one_smul x := asPair_injective (complexPairScale_one (asPair x))
  mul_smul z w x := asPair_injective (complexPairScale_mul z w (asPair x))
  smul_zero z := asPair_injective ((complexPairScale (X:=X) z).map_zero)
  smul_add z x y := asPair_injective ((complexPairScale z).map_add (asPair x) (asPair y))
  zero_smul x := by
    apply asPair_injective
    change complexPairScale (0:ℂ) (asPair x)=0
    simp
  add_smul z w x := by
    apply asPair_injective
    change complexPairScale (z+w) (asPair x)=complexPairScale z (asPair x)+complexPairScale w (asPair x)
    apply Prod.ext <;> simp only [complexPairScale_apply,Complex.add_re,Complex.add_im,Prod.fst_add,
       Prod.snd_add] <;> module

theorem asPair_smul (z : ℂ) (x : RotatedJetPair X) :
    asPair (z • x)=complexPairScale z (asPair x) := rfl

private def orbitNorms (x : RotatedJetPair X) : Set ℝ :=
  Set.range (fun z : {z : ℂ // ‖z‖=1} => ‖complexPairScale z.val (asPair x)‖)

private theorem orbitNorms_nonempty (x : RotatedJetPair X) : (orbitNorms x).Nonempty :=
  ⟨_,⟨⟨1,norm_one⟩,rfl⟩⟩

private theorem orbitNorms_bdd (x : RotatedJetPair X) : BddAbove (orbitNorms x) := by
  refine ⟨(3:ℝ)/2*‖asPair x‖,?_⟩
  rintro _ ⟨z,rfl⟩
  simpa only [z.property,mul_one] using complexPairScale_norm_le z.val (asPair x)

instance : Norm (RotatedJetPair X) := ⟨fun x => sSup (orbitNorms x)⟩

theorem rotation_le_norm (x : RotatedJetPair X) {z : ℂ} (hz : ‖z‖=1) :
    ‖complexPairScale z (asPair x)‖≤‖x‖ :=
  le_csSup (orbitNorms_bdd x) ⟨⟨z,hz⟩,rfl⟩

theorem pair_le_norm (x : RotatedJetPair X) : ‖asPair x‖≤‖x‖ := by
  simpa only [complexPairScale_one] using rotation_le_norm x (z:=1) norm_one

theorem norm_le_pair (x : RotatedJetPair X) : ‖x‖≤(3:ℝ)/2*‖asPair x‖ := by
  apply csSup_le (orbitNorms_nonempty x)
  rintro _ ⟨z,rfl⟩
  simpa only [z.property,mul_one] using complexPairScale_norm_le z.val (asPair x)

private theorem norm_triangle (x y : RotatedJetPair X) : ‖x+y‖≤‖x‖+‖y‖ := by
  apply csSup_le (orbitNorms_nonempty _)
  rintro _ ⟨z,rfl⟩
  change ‖complexPairScale z.val (asPair x+asPair y)‖≤_
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (rotation_le_norm x z.property) (rotation_le_norm y z.property))

private theorem norm_smul_upper (z : ℂ) (x : RotatedJetPair X) : ‖z • x‖≤‖z‖*‖x‖ := by
  by_cases hz : z=0
  · subst z
    rw [zero_smul,norm_zero,zero_mul]
    exact (norm_le_pair 0).trans_eq (by change (3:ℝ)/2*‖(0:X×X)‖=0; simp)
  have hz' : 0<‖z‖ := norm_pos_iff.mpr hz
  apply csSup_le (orbitNorms_nonempty _)
  rintro _ ⟨w,rfl⟩
  let s := (w.val*z)/(‖z‖:ℂ)
  have hs : ‖s‖=1 := by
    dsimp [s]
    rw [norm_div,norm_mul,w.property,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hz'.le,div_self hz'.ne']
  have he : w.val*z=(‖z‖:ℂ)*s := by
    dsimp [s]
    field_simp [show (‖z‖:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hz'.ne']
  change ‖complexPairScale w.val (asPair (z • x))‖≤_
  rw [asPair_smul,←complexPairScale_mul,he,complexPairScale_mul,complexPairScale_real,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hz'.le]
  exact mul_le_mul_of_nonneg_left (rotation_le_norm x hs) hz'.le

private theorem norm_smul_eq (z : ℂ) (x : RotatedJetPair X) : ‖z • x‖=‖z‖*‖x‖ := by
  apply le_antisymm (norm_smul_upper z x)
  by_cases hz : z=0
  · rw [hz,norm_zero,zero_mul]
    exact (norm_nonneg (asPair ((0:ℂ) • x))).trans (pair_le_norm _)
  have h := norm_smul_upper z⁻¹ (z • x)
  rw [smul_smul,inv_mul_cancel₀ hz,one_smul,norm_inv,inv_mul_eq_div,
    le_div_iff₀ (norm_pos_iff.mpr hz),mul_comm] at h
  exact h

private def rotatedCore (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace.Core ℂ (RotatedJetPair X) where
  norm_nonneg x := (norm_nonneg _).trans (pair_le_norm x)
  norm_smul := norm_smul_eq
  norm_triangle := norm_triangle
  norm_eq_zero_iff x := by
    constructor
    · intro h
      apply asPair_injective
      exact norm_le_zero_iff.mp ((pair_le_norm x).trans_eq h)
    · rintro rfl
      exact le_antisymm ((norm_le_pair 0).trans_eq (by
        change (3:ℝ)/2*‖(0:X×X)‖=0
        simp)) ((norm_nonneg (asPair (0:RotatedJetPair X))).trans (pair_le_norm _))

instance : NormedAddCommGroup (RotatedJetPair X) := NormedAddCommGroup.ofCore (rotatedCore X)
instance : NormedSpace ℂ (RotatedJetPair X) := NormedSpace.ofCore (rotatedCore X)

theorem dist_ofPair_le (x y : X×X) : dist (ofPair x) (ofPair y)≤(3:ℝ)/2*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact norm_le_pair (ofPair x-ofPair y)

theorem dist_le_ofPair (x y : X×X) : dist x y≤dist (ofPair x) (ofPair y) := by
  rw [dist_eq_norm,dist_eq_norm]
  exact pair_le_norm (ofPair x-ofPair y)

instance [CompleteSpace X] : CompleteSpace (RotatedJetPair X) := by
  have hLip : LipschitzWith (3/2) (ofPair (X:=X)) :=
    LipschitzWith.of_dist_le_mul (fun x y => by exact_mod_cast dist_ofPair_le x y)
  have hAnti : AntilipschitzWith 1 (ofPair (X:=X)) :=
    AntilipschitzWith.of_le_mul_dist (fun x y => by simpa only [NNReal.coe_one,one_mul] using dist_le_ofPair x y)
  apply completeSpace_iff_isComplete_univ.mpr
  rw [←ofPair_surjective.range_eq]
  exact hAnti.isComplete_range hLip.uniformContinuous

#print axioms pair_le_norm
#print axioms norm_le_pair

end RotatedJetPair
end
end FeigenbaumTangency
