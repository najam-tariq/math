import NT.DynamicalSystems.InformationDimension.PhaseDynamics

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

namespace FOY
noncomputable section

def wordsAtLength (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (fun w : Fin n → Bool => List.ofFn w)

theorem mem_wordsAtLength {n : ℕ} {w : List Bool} :
    w ∈ wordsAtLength n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst n
    exact Finset.mem_image.mpr ⟨fun i => w[i.val],Finset.mem_univ _,List.ofFn_getElem⟩

theorem agree_of_in_addressCylinder {w : List Bool} {x y : Address}
    (hx : x ∈ Strips.addressCylinder w) (hy : y ∈ Strips.addressCylinder w)
    {i : ℕ} (hi : i < w.length) : x i = y i := by
  have h₁ : prefixWord w.length x = w := hx
  have h₂ : prefixWord w.length y = w := hy
  have ht₁ := prefixWord_getElem w.length x i ((prefixWord_length _ _).symm ▸ hi)
  have ht₂ := prefixWord_getElem w.length y i ((prefixWord_length _ _).symm ▸ hi)
  rw [← ht₁,← ht₂]
  congr 1
  exact h₁.trans h₂.symm

theorem wordsAtLength_disjoint (n : ℕ) :
    (↑(wordsAtLength n) : Set (List Bool)).PairwiseDisjoint Strips.addressCylinder := by
  intro u hu v hv hne
  refine Set.disjoint_left.mpr (fun x hx hy => hne ?_)
  change u ∈ wordsAtLength n at hu
  change v ∈ wordsAtLength n at hv
  have he₁ : prefixWord u.length x = u := hx
  have he₂ : prefixWord v.length x = v := hy
  rw [mem_wordsAtLength.mp hu] at he₁
  rw [mem_wordsAtLength.mp hv] at he₂
  exact he₁.symm.trans he₂

/-- A finite-coordinate cylinder is a disjoint union of initial word
cylinders of a common finite length. The actual positions need not be consecutive. -/
theorem finite_cylinder_as_prefix_union (S : Finset ℕ) (T : ℕ → Set Bool) :
    ∃ F : Finset (List Bool),
      Set.pi (↑S : Set ℕ) T = (⋃ w ∈ F, Strips.addressCylinder w) ∧
        (↑F : Set (List Bool)).PairwiseDisjoint Strips.addressCylinder := by
  classical
  let n := S.sup id+1
  let D := Set.pi (↑S : Set ℕ) T
  let F := (wordsAtLength n).filter fun w => Strips.addressCylinder w ⊆ D
  refine ⟨F,?_,?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      let w := prefixWord n x
      have hlen : w.length = n := prefixWord_length _ _
      have hxw : x ∈ Strips.addressCylinder w := by
        change prefixWord w.length x = w
        rw [hlen]
      have hwd : Strips.addressCylinder w ⊆ D := by
        intro y hy i hi
        have hsup : i ≤ S.sup id := Finset.le_sup (f := id) hi
        have hi' : i < w.length := by rw [hlen]; exact Nat.lt_succ_of_le hsup
        rw [← agree_of_in_addressCylinder hxw hy hi']
        exact hx i hi
      exact Set.mem_iUnion₂.mpr ⟨w,Finset.mem_filter.mpr ⟨mem_wordsAtLength.mpr hlen,hwd⟩,hxw⟩
    · intro x hx
      obtain ⟨w,hw,hxw⟩ := Set.mem_iUnion₂.mp hx
      exact (Finset.mem_filter.mp hw).2 hxw
  · intro u hu v hv hne
    change u ∈ F at hu
    change v ∈ F at hv
    exact wordsAtLength_disjoint n (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hne

/-- The full sequence of angular itinerary digits under uniform phase
has the exact countable Bernoulli product distribution. -/
theorem Params.phaseAddress_preserving (P : Params) :
    MeasurePreserving P.phaseAddress phaseLaw P.addressLaw := by
  refine ⟨P.phaseAddress_measurable,?_⟩
  change phaseLaw.map P.phaseAddress = infinitePi (fun _ : ℕ => P.bitMass.toMeasure)
  apply eq_infinitePi
  intro S T hT
  obtain ⟨F,hF,hd⟩ := finite_cylinder_as_prefix_union S T
  have hsame : (phaseLaw.map P.phaseAddress) (Set.pi (↑S : Set ℕ) T) =
      P.addressLaw (Set.pi (↑S : Set ℕ) T) := by
    rw [hF, measure_biUnion_finset hd (fun w _ => Strips.addressCylinder_measurable w),
      measure_biUnion_finset hd (fun w _ => Strips.addressCylinder_measurable w)]
    apply Finset.sum_congr rfl
    intro w _
    rw [Measure.map_apply P.phaseAddress_measurable (Strips.addressCylinder_measurable w)]
    exact P.phaseCylinder_mass_matches_addressLaw w
  rw [hsame]
  exact infinitePi_pi _ (fun i _ => hT i)

/-- The two normalized angular branches, with the paper's half-open
endpoint convention, define a genuine piecewise affine full-branch map. -/
theorem Params.phaseAddress_advances (P : Params) (y : ℝ) :
    P.phaseAddress (P.phaseAdvance y) = tailAddress 1 (P.phaseAddress y) :=
  (P.phaseAddress_tail y).symm

#print axioms Params.phaseAddress_preserving

end
end FOY
