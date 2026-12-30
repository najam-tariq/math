import NT.DynamicalSystems.BasinCrisis.ActualPrecriticalFullLift

namespace BasinCrisis

open Set Filter Function
open scoped Topology
noncomputable section

/-- The literal deck law retains the integer degree of the
horizontal lift and the unit degree of the angular lift. -/
def ExactPhysicalDeck (L : LiftState→LiftState) (degree : ℤ) : Prop :=
  ∀ j l : ℤ, ∀ p, L (p+deckTranslation j l)=L p+deckTranslation (degree*j) l

theorem ExactPhysicalDeck.equivariant {L : LiftState→LiftState} {degree : ℤ}
    (h : ExactPhysicalDeck L degree) : LiftDeckEquivariant L :=
  fun j l => ⟨_,h j l⟩

/-- The two unit translations suffice to establish the exact law
for every choice of real representative. -/
theorem exactPhysicalDeck_of_unit_shifts (L : LiftState→LiftState) (degree : ℤ)
    (hX : ∀ p, L (p+(1,0,0))=L p+((degree:ℝ),0,0))
    (hΘ : ∀ p, L (p+(0,1,0))=L p+(0,1,0)) :
    ExactPhysicalDeck L degree := by
  let R (p : LiftState) : LiftState := ((degree:ℝ)*p.1,p.2.1,0)
  let E (p : LiftState) := L p-R p
  have h₁ (p : LiftState) : R (p+(1,0,0))=R p+((degree:ℝ),0,0) := by
    rcases p with ⟨x,θ,z⟩
    simp only [R,Prod.mk_add_mk,add_zero,mul_add,mul_one]
  have h₂ (p : LiftState) : R (p+(0,1,0))=R p+(0,1,0) := by
    rcases p with ⟨x,θ,z⟩
    simp only [R,Prod.mk_add_mk,add_zero]
  have h₃ (j l : ℤ) (p : LiftState) : R (p+deckTranslation j l)=R p+deckTranslation (degree*j) l := by
    rcases p with ⟨x,θ,z⟩
    simp only [R,deckTranslation,Prod.mk_add_mk,add_zero,mul_add,Int.cast_mul]
  have px (θ z : ℝ) : Periodic (fun x => E (x,θ,z)) 1 := fun x => by
    change E (x+1,θ,z)=E (x,θ,z)
    rw [← show ((x,θ,z):LiftState)+(1,0,0)=(x+1,θ,z) by simp [Prod.mk_add_mk]]
    unfold E
    rw [hX,h₁,add_sub_add_right_eq_sub]
  have pθ (x z : ℝ) : Periodic (fun θ => E (x,θ,z)) 1 := fun θ => by
    change E (x,θ+1,z)=E (x,θ,z)
    rw [← show ((x,θ,z):LiftState)+(0,1,0)=(x,θ+1,z) by simp [Prod.mk_add_mk]]
    unfold E
    rw [hΘ,h₂,add_sub_add_right_eq_sub]
  intro j l p
  have he : E (p+deckTranslation j l)=E p := by
    rcases p with ⟨x,θ,z⟩
    have hx := (px (θ+(l:ℝ)) z).int_mul j x
    have ht := (pθ x z).int_mul l θ
    change E (x+(j:ℝ)*1,θ+(l:ℝ),z)=E (x,θ+(l:ℝ),z) at hx
    change E (x,θ+(l:ℝ)*1,z)=E (x,θ,z) at ht
    rw [mul_one] at hx ht
    simpa only [deckTranslation,Prod.mk_add_mk,add_zero] using hx.trans ht
  unfold E at he
  rw [h₃] at he
  calc
    L (p+deckTranslation j l) =
        (L (p+deckTranslation j l)-(R p+deckTranslation (degree*j) l))+
          (R p+deckTranslation (degree*j) l) := (sub_add_cancel _ _).symm
    _ = L p+deckTranslation (degree*j) l := by rw [he]; abel

theorem liftProjection_add_deck (p : LiftState) (j l : ℤ) :
    liftProjection (p+deckTranslation j l)=liftProjection p := by
  have hz (i : ℤ) : (((i:ℤ):ℝ):Circle)=0 := by
    apply (AddCircle.coe_eq_zero_iff _).2
    exact ⟨i,by simp [zsmul_eq_mul]⟩
  apply Prod.ext
  · change ((p.1+(j:ℝ):ℝ):Circle)=(p.1:Circle)
    rw [AddCircle.coe_add,hz,add_zero]
  · apply Prod.ext
    · change ((p.2.1+(l:ℝ):ℝ):Circle)=(p.2.1:Circle)
      rw [AddCircle.coe_add,hz,add_zero]
    · exact add_zero _

private def basinLiftChoice (x : State) : LiftState :=
  (liftProjection_openQuotient.surjective x).choose

private theorem basinLiftChoice_projects (x : State) : liftProjection (basinLiftChoice x)=x :=
  (liftProjection_openQuotient.surjective x).choose_spec

/-- Descend a real physical lift without assuming a continuous
choice of representatives. -/
def quotientPhysicalLift (L : LiftState→LiftState) (x : State) : State :=
  liftProjection (L (basinLiftChoice x))

theorem quotientPhysicalLift_semiconj {L : LiftState→LiftState} {degree : ℤ}
    (hDeck : ExactPhysicalDeck L degree) : Semiconj liftProjection L (quotientPhysicalLift L) := by
  intro p
  obtain ⟨j,l,h⟩ := liftProjection_fiber_translation (basinLiftChoice_projects (liftProjection p))
  change liftProjection (L p)=liftProjection (L (basinLiftChoice (liftProjection p)))
  rw [h,hDeck,liftProjection_add_deck]

theorem quotientPhysicalLift_continuous {L : LiftState→LiftState} {degree : ℤ}
    (hL : Continuous L) (hDeck : ExactPhysicalDeck L degree) :
    Continuous (quotientPhysicalLift L) := by
  apply liftProjection_openQuotient.continuous_comp_iff.mp
  have he : quotientPhysicalLift L ∘ liftProjection = liftProjection ∘ L :=
    funext fun p => (quotientPhysicalLift_semiconj hDeck p).symm
  rw [he]
  exact liftProjection_openQuotient.continuous.comp hL

#print axioms exactPhysicalDeck_of_unit_shifts
#print axioms quotientPhysicalLift_semiconj
#print axioms quotientPhysicalLift_continuous

end
end BasinCrisis
