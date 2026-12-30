import NT.DiscreteGeometry.MixedPackings.FairGapProjection

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TSStack
noncomputable section

theorem pair_bool_product_preserving {K : Bool→Type*} [∀ b, MeasurableSpace (K b)]
    (ν : (b : Bool)→Measure (K b)) [∀ b, IsProbabilityMeasure (ν b)] :
    MeasurePreserving (fun ω : (b : Bool)→K b => (ω false,ω true))
      (infinitePi ν) ((ν false).prod (ν true)) := by
  let f (ω : (b : Bool)→K b) := (ω false,ω true)
  have hf : Measurable f := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine ⟨hf,Measure.prod_eq (fun A B hA hB => ?_) |>.symm⟩
  let C : (b : Bool)→Set (K b) := Bool.rec (motive := fun b => Set (K b)) A B
  have hC (b : Bool) : MeasurableSet (C b) := by cases b <;> assumption
  have he : f ⁻¹' (A ×ˢ B)=Set.pi univ C := by
    ext ω
    constructor
    · intro h b _
      cases b
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨h false (mem_univ _),h true (mem_univ _)⟩
  rw [Measure.map_apply hf (hA.prod hB),he,infinitePi_pi_univ ν hC,tprod_fintype]
  simp [Fintype.prod_bool,C,mul_comm]

/-- Separate nonpositive indices (past and the crossing gap) from
strictly positive indices (future), each in order of distance. -/
def splitIndex : ℤ ≃ Bool×ℕ where
  toFun i := match i with
    | .ofNat 0 => (false,0)
    | .ofNat (n+1) => (true,n)
    | .negSucc n => (false,n+1)
  invFun p := match p with
    | (false,0) => 0
    | (false,n+1) => Int.negSucc n
    | (true,n) => Int.ofNat (n+1)
  left_inv i := by cases i with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
  right_inv p := by
    obtain ⟨b,n⟩ := p
    cases b <;> cases n <;> rfl

def pastAndFuture (ω : ℤ→Bool) : (ℕ→Bool) × (ℕ→Bool) :=
  (fun n => ω (-(n:ℤ)),fun n => ω ((n:ℤ)+1))

/-- An ordinary bi-infinite mark sequence splits at zero into two
independent fair streams. The first stream includes the crossing
mark. No appeal to an external renewal independence axiom is needed. -/
theorem pastAndFuture_preserving :
    MeasurePreserving pastAndFuture (fairLaw ℤ) ((fairLaw ℕ).prod (fairLaw ℕ)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Bool×ℕ => Bool) splitIndex
  have hE : MeasurePreserving e (fairLaw ℤ) (fairLaw (Bool×ℕ)) := by
    refine ⟨e.measurable,?_⟩
    exact infinitePi_map_piCongrLeft (fun _ : Bool×ℕ => fairBit.toMeasure) splitIndex
  let c := MeasurableEquiv.curry Bool ℕ Bool
  have hC : MeasurePreserving c (fairLaw (Bool×ℕ))
      (infinitePi fun _ : Bool => fairLaw ℕ) := by
    refine ⟨c.measurable,?_⟩
    exact infinitePi_map_curry (fun (_ : Bool) (_ : ℕ) => fairBit.toMeasure)
  have hP := pair_bool_product_preserving (fun _ : Bool => fairLaw ℕ)
  have h := hP.comp (hC.comp hE)
  have he : (fun ω : Bool→(ℕ→Bool) => (ω false,ω true)) ∘ (c ∘ e) = pastAndFuture := by
    funext ω
    apply Prod.ext
    · funext n
      change (e ω) (false,n) = ω (-(n:ℤ))
      have h : splitIndex (-(n:ℤ))=(false,n) := by cases n <;> rfl
      rw [← h]
      exact MeasurableEquiv.piCongrLeft_apply_apply splitIndex (β := fun _ : Bool×ℕ => Bool) ω _
    · funext n
      change (e ω) (true,n) = ω ((n:ℤ)+1)
      have h : splitIndex ((n:ℤ)+1)=(true,n) := rfl
      rw [← h]
      exact MeasurableEquiv.piCongrLeft_apply_apply splitIndex (β := fun _ : Bool×ℕ => Bool) ω _
  rwa [he] at h

#print axioms pastAndFuture_preserving

end
end TSStack
