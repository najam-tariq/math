import NT.DiscreteGeometry.MixedPackings.SuspensionTranslation

open Set Real MeasureTheory
open scoped ENNReal

namespace TSStack
noncomputable section

def ambientStack (x : SuspensionAmbient) : Stacking :=
  ⟨fun i => bitGap (x.1 i),x.2.2,-x.2.1⟩

theorem ambientStack_horizontal (x : SuspensionAmbient) (j : ℤ) :
    (ambientStack x).horizontal j=x.2.2+(clockStack x.1).horizontal j := by
  simp [ambientStack,clockStack,Stacking.horizontal]

theorem ambientStack_vertical (x : SuspensionAmbient) (j : ℤ) :
    (ambientStack x).vertical j= -x.2.1+(clockStack x.1).vertical j := by
  simp [ambientStack,clockStack,Stacking.vertical]

theorem asReal_add (x y : Z3) : asReal (x+y)=asReal x+asReal y := by
  funext j
  simp [asReal,Pi.add_apply]

theorem asReal_sub (x y : Z3) : asReal (x-y)=asReal x-asReal y := by
  funext j
  simp [asReal,Pi.sub_apply]

theorem Stacking.lattice_translate_same_centers (S : Stacking) {d : Z3} (hd : D3 d) :
    (S.translated (asReal d)).euclideanCenters=S.euclideanCenters := by
  ext x
  constructor
  · rintro ⟨⟨i,z⟩,rfl⟩
    refine ⟨(i,⟨z.1+d,D3_add z.2 hd⟩),?_⟩
    change toEuclidean (S.center (i,⟨z.1+d,D3_add z.2 hd⟩)) =
      toEuclidean ((S.translated (asReal d)).center (i,z))
    congr 1
    simp only [Stacking.center,Stacking.translated_horizontal,Stacking.translated_vertical,asReal_add]
    congr 1
    abel
  · rintro ⟨⟨i,z⟩,rfl⟩
    refine ⟨(i,⟨z.1-d,D3_sub z.2 hd⟩),?_⟩
    change toEuclidean ((S.translated (asReal d)).center (i,⟨z.1-d,D3_sub z.2 hd⟩)) =
      toEuclidean (S.center (i,z))
    congr 1
    simp only [Stacking.center,Stacking.translated_horizontal,Stacking.translated_vertical,asReal_sub]
    congr 1
    abel

theorem ambientStack_rebase (g : SuspensionSymmetry) (x : SuspensionAmbient) :
    ambientStack (g+ᵥx)=((ambientStack x).rebase g.1).translated g.2.1 := by
  have hV : - (x.2.1-(clockStack x.1).vertical g.1) =
      -x.2.1+(clockStack x.1).vertical g.1 := by ring
  change ambientStack (suspensionRebase g x)=_
  change
    Stacking.mk (fun i => bitGap (x.1 (g.1+i)))
      (x.2.2+(clockStack x.1).horizontal g.1+g.2.1)
      (-(x.2.1-(clockStack x.1).vertical g.1)) =
    Stacking.mk (fun i => bitGap (x.1 (g.1+i)))
      ((ambientStack x).horizontal g.1+g.2.1) ((ambientStack x).vertical g.1)
  rw [ambientStack_horizontal,ambientStack_vertical,hV]

theorem suspensionRebase_same_centers (g : SuspensionSymmetry) (x : SuspensionAmbient) :
    (ambientStack (g+ᵥx)).euclideanCenters=(ambientStack x).euclideanCenters := by
  rw [ambientStack_rebase]
  obtain ⟨z,hz⟩ := (fccSpan_iff g.2.1).mp g.2.2
  rw [← hz,Stacking.lattice_translate_same_centers _ z.2,Stacking.rebase_same_centers]

theorem toEuclidean_add (p q : Point) : toEuclidean (p+q)=toEuclidean p+toEuclidean q := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

theorem physicalMove_translates_centers (t : ℝ) (a : R3) (x : SuspensionAmbient) :
    (ambientStack (physicalMove t a x)).euclideanCenters =
      (fun z => z+toEuclidean (a,t)) '' (ambientStack x).euclideanCenters := by
  have he (p : Index) : (ambientStack (physicalMove t a x)).center p =
      (ambientStack x).center p+(a,t) := by
    simp only [Stacking.center,ambientStack_horizontal,ambientStack_vertical]
    change (x.2.2+a+(clockStack x.1).horizontal p.1+asReal p.2.1,
      -(x.2.1+ -t)+(clockStack x.1).vertical p.1) =
      (x.2.2+(clockStack x.1).horizontal p.1+asReal p.2.1+a,
        -x.2.1+(clockStack x.1).vertical p.1+t)
    refine Prod.ext ?_ ?_
    · abel
    · ring
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨toEuclidean ((ambientStack x).center p),⟨p,rfl⟩,?_⟩
    change toEuclidean ((ambientStack x).center p)+toEuclidean (a,t)=
      toEuclidean ((ambientStack (physicalMove t a x)).center p)
    rw [← toEuclidean_add,he]
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    refine ⟨p,?_⟩
    change toEuclidean ((ambientStack (physicalMove t a x)).center p)=_
    rw [he,toEuclidean_add]
    rfl

/-- The normalized suspension law is stationary as a law of the
geometric packing. Every test of the set of centers has the same
integral after any four-dimensional translation. -/
theorem suspended_packing_stationary (t : ℝ) (a : R3)
    (Φ : Set (EuclideanSpace ℝ (Fin 4)) → ℝ≥0∞) :
    (∫⁻ x, Φ ((fun z => z+toEuclidean (a,t)) '' (ambientStack x).euclideanCenters) ∂suspensionLaw) =
      ∫⁻ x, Φ (ambientStack x).euclideanCenters ∂suspensionLaw := by
  simp_rw [← physicalMove_translates_centers]
  exact suspension_translate_invariant t a (fun x => Φ (ambientStack x).euclideanCenters)
    (fun g x => congrArg Φ (suspensionRebase_same_centers g x))

#print axioms suspensionRebase_same_centers
#print axioms suspended_packing_stationary

end
end TSStack
