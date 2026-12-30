import NT.DynamicalSystems.BasinCrisis.FullFeedbackPostcritical

namespace BasinCrisis

open Set Function Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

def deckTranslation (j k : ℤ) : LiftState := ((j:ℝ),((k:ℝ),0))

/-- The angle and height coordinates of the literal reference
lift. Neither expression depends on the expanding degree. -/
def referenceCenterLift (δ ν ε η μ : ℝ) (p : LiftState) : ℝ×ℝ :=
  (p.2.1+ν+(δ/(2*Real.pi))*(sin (2*Real.pi*p.1)*sin (2*Real.pi*p.2.1)+sin (4*Real.pi*p.1)*cos (2*Real.pi*p.2.1)),
    p.2.2-ε*radial p.2.2+ε*(η*(1-cos (2*Real.pi*p.1))-μ))

def referenceRealLift (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) : LiftState :=
  ((4*(k:ℝ)+1)*p.1,referenceCenterLift δ ν ε η μ p)

/-- The exact lifted reference projects to the already checked
physical map, regardless of the real angular representatives. -/
theorem referenceRealLift_semiconj (k : ℕ) (δ ν ε η μ : ℝ) :
    Semiconj liftProjection (referenceRealLift k δ ν ε η μ) (reference k δ ν ε η μ) := by
  intro p
  rcases p with ⟨x,θ,z⟩
  apply Prod.ext
  · change (((4*(k:ℝ)+1)*x:ℝ):Circle)=(4*k+1) • (x:Circle)
    rw [show 4*(k:ℝ)+1=((4*k+1:ℕ):ℝ) by push_cast; ring,←nsmul_eq_mul,AddCircle.coe_nsmul]
  · apply Prod.ext
    · change ((θ+ν+(δ/(2*Real.pi))*(sin (2*Real.pi*x)*sin (2*Real.pi*θ)+
        sin (4*Real.pi*x)*cos (2*Real.pi*θ)):ℝ):Circle)=angle δ ν (x:Circle) (θ:Circle)
      rw [angle,sin1_coe_all,sin1_coe_all,sin2_coe_all,cos1_coe_all]
      repeat rw [AddCircle.coe_add]
      abel
    · change z-ε*radial z+ε*(η*(1-cos (2*Real.pi*x))-μ)=realHeight ε η μ (x:Circle) z
      rw [realHeight,forcing,cos1_coe_all]

/-- The two center coordinates of the reference lift are smooth. -/
theorem referenceCenterLift_contDiff (δ ν ε η μ : ℝ) :
    ContDiff ℝ 2 (referenceCenterLift δ ν ε η μ) := by
  unfold referenceCenterLift radial
  fun_prop

theorem referenceCenterLift_equivariant (δ ν ε η μ : ℝ) (j k : ℤ) (p : LiftState) :
    referenceCenterLift δ ν ε η μ (p+deckTranslation j k)=referenceCenterLift δ ν ε η μ p+((k:ℝ),0) := by
  have hs (x : ℝ) (n : ℤ) : sin (2*Real.pi*(x+(n:ℝ)))=sin (2*Real.pi*x) := by
    rw [show 2*Real.pi*(x+(n:ℝ))=2*Real.pi*x+(n:ℝ)*(2*Real.pi) by ring,sin_add_int_mul_two_pi]
  have hc (x : ℝ) (n : ℤ) : cos (2*Real.pi*(x+(n:ℝ)))=cos (2*Real.pi*x) := by
    rw [show 2*Real.pi*(x+(n:ℝ))=2*Real.pi*x+(n:ℝ)*(2*Real.pi) by ring,cos_add_int_mul_two_pi]
  have hd (x : ℝ) (n : ℤ) : sin (4*Real.pi*(x+(n:ℝ)))=sin (4*Real.pi*x) := by
    rw [show 4*Real.pi*(x+(n:ℝ))=4*Real.pi*x+((2*n:ℤ):ℝ)*(2*Real.pi) by push_cast; ring,sin_add_int_mul_two_pi]
  unfold referenceCenterLift deckTranslation
  simp only [Prod.fst_add,Prod.snd_add,hs,hc,hd,add_zero]
  congr 1
  <;> ring

theorem fderiv_eq_of_translation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E→F) (hg : Differentiable ℝ g) (a : E) (b : F)
    (he : ∀ x, g (x+a)=g x+b) (x : E) : fderiv ℝ g (x+a)=fderiv ℝ g x := by
  have h₁ : HasFDerivAt (fun y => g (y+a)) (fderiv ℝ g (x+a)) x := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using
      ((hg (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a))
  have hEq : (fun y => g (y+a))=fun y => g y+b := funext he
  rw [hEq] at h₁
  exact h₁.unique ((hg x).hasFDerivAt.add_const b)

/-- Equivariance under the lifted angle translations makes its
two derivatives periodic. Bounding them on a compact unit
rectangle with the physical height range bounds the entire
lifted physical band. -/
theorem derivative_bounds_on_lift_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : LiftState→E) (hg : ContDiff ℝ 2 g)
    (hDeck : ∀ j k : ℤ, ∃ b : E, ∀ p, g (p+deckTranslation j k)=g p+b)
    (lo hi : ℝ) :
    ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ ∀ p : LiftState, p.2.2∈Icc lo hi →
      ‖fderiv ℝ g p‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ H := by
  let G := fderiv ℝ g
  let D := fderiv ℝ G
  let K : Set LiftState := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc lo hi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hDiff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hG : ContDiff ℝ 1 G := hg.fderiv_right (by norm_num)
  have hD : Continuous D := hG.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨H,hH⟩ := hK.exists_bound_of_continuousOn (f := D) hD.continuousOn
  refine ⟨max B 0,max H 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro p hp
  let j := ⌊p.1⌋
  let k := ⌊p.2.1⌋
  let q : LiftState := (Int.fract p.1,(Int.fract p.2.1,p.2.2))
  have hq : q∈K :=
    ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hp⟩
  have hTrans : q+deckTranslation j k=p := by
    rcases p with ⟨x,θ,z⟩
    change (Int.fract x+(⌊x⌋:ℤ), (Int.fract θ+(⌊θ⌋:ℤ),z+0))=(x,(θ,z))
    simp only [Int.fract,sub_add_cancel,add_zero]
  obtain ⟨b,he⟩ := hDeck j k
  have hg' (x : LiftState) : G (x+deckTranslation j k)=G x :=
    fderiv_eq_of_translation g hDiff _ b he x
  have hD' : D (q+deckTranslation j k)=D q :=
    fderiv_eq_of_translation G hG.differentiable_one _ 0 (fun x => (hg' x).trans (add_zero _).symm) q
  change ‖G p‖ ≤ max B 0 ∧ ‖D p‖ ≤ max H 0
  rw [←hTrans,hg' q,hD']
  exact ⟨(hB q hq).trans (le_max_left _ _),(hH q hq).trans (le_max_left _ _)⟩

theorem referenceRealLift_fderiv (k : ℕ) (δ ν ε η μ : ℝ) (p : LiftState) :
    fderiv ℝ (referenceRealLift k δ ν ε η μ) p=
      (((4*(k:ℝ)+1) • ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).prod
        (fderiv ℝ (referenceCenterLift δ ν ε η μ) p)) := by
  have h₁ : HasFDerivAt (fun x : LiftState => (4*(k:ℝ)+1)*x.1)
      ((4*(k:ℝ)+1) • ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)) p :=
    by
      simpa only [Pi.smul_apply,smul_eq_mul] using
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).hasFDerivAt (x := p)).const_smul (4*(k:ℝ)+1)
  have h₂ := ((referenceCenterLift_contDiff δ ν ε η μ).differentiable (by norm_num) p).hasFDerivAt
  exact (h₁.prodMk h₂).fderiv

set_option maxHeartbeats 650000 in
/-- For the literal lifted reference, large degree gives an open
cone range for all-coordinate derivative perturbations. A uniform
bound on their Hessians follows from their own deck equivariance
and C² regularity on the physical height band. -/
theorem reference_lift_robust_cone (δ ν ε η μ lo hi : ℝ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ L : LiftState→LiftState, ContDiff ℝ 2 L →
      (∀ j h : ℤ, ∃ b : LiftState, ∀ p, L (p+deckTranslation j h)=L p+b) →
      (∀ p : LiftState, p.2.2∈Icc lo hi →
        ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖ ≤ 1) →
      ∃ B H : ℝ,
        HorizontalConeJetBounds L {p | p.2.2∈Icc lo hi} (4*(k:ℝ)) 1 B H := by
  let G := referenceCenterLift δ ν ε η μ
  obtain ⟨B,_,hB₀,_,hRef⟩ := derivative_bounds_on_lift_band G (referenceCenterLift_contDiff δ ν ε η μ)
    (fun j h => ⟨((h:ℝ),0),referenceCenterLift_equivariant δ ν ε η μ j h⟩) lo hi
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (B+4)
  refine ⟨k₀,?_⟩
  intro k hk L hL hDeck hNear
  obtain ⟨_,H,_,hH₀,hH⟩ := derivative_bounds_on_lift_band L hL hDeck lo hi
  let Λ := 4*(k:ℝ)
  have hk' : (k₀:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hLarge : B+4 ≤ Λ := by dsimp [Λ]; linarith only [hk₀,hk',hB₀]
  have hΛ : 1<Λ := by linarith only [hLarge,hB₀]
  refine ⟨B+1,H,⟨hΛ,by norm_num,by positivity,hH₀,?_,?_,?_,?_,?_,?_⟩⟩
  · have h : Λ≤Λ^2 := by
      rw [pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hΛ.le (zero_lt_one.trans hΛ).le
    linarith only [hLarge,h]
  · intro p hp v hv
    let T := fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p
    have ht := T.le_opNorm (1,v)
    have hv' : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    rw [hv',mul_one] at ht
    have hf := (norm_fst_le (T (1,v))).trans (ht.trans (hNear p hp))
    change |((fderiv ℝ L p) (1,v)).1-((fderiv ℝ (referenceRealLift k δ ν ε η μ) p) (1,v)).1| ≤ 1 at hf
    rw [referenceRealLift_fderiv] at hf
    change |((fderiv ℝ L p) (1,v)).1-(4*(k:ℝ)+1)*1| ≤ 1 at hf
    linarith only [(abs_le.mp hf).1]
  · intro p hp v hv
    let T := fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p
    have hv' : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    have h1 : ‖T (1,v)‖ ≤ 1 := by
      have ht := T.le_opNorm (1,v)
      rw [hv',mul_one] at ht
      exact ht.trans (hNear p hp)
    have h2 : ‖fderiv ℝ G p (1,v)‖ ≤ B := by
      have hd := (fderiv ℝ G p).le_opNorm (1,v)
      rw [hv',mul_one] at hd
      exact hd.trans (hRef p hp).1
    have hf : |((fderiv ℝ L p) (1,v)).1-(4*(k:ℝ)+1)*1| ≤ 1 := by
      have hh := (norm_fst_le (T (1,v))).trans h1
      change |((fderiv ℝ L p) (1,v)).1-((fderiv ℝ (referenceRealLift k δ ν ε η μ) p) (1,v)).1| ≤ 1 at hh
      rwa [referenceRealLift_fderiv] at hh
    have hL₁ : Λ ≤ (fderiv ℝ L p (1,v)).1 := by dsimp [Λ]; linarith only [(abs_le.mp hf).1]
    have hEq : (fderiv ℝ L p (1,v)).2=(T (1,v)).2+fderiv ℝ G p (1,v) := by
      unfold T
      rw [referenceRealLift_fderiv]
      change _ = _-fderiv ℝ G p (1,v)+fderiv ℝ G p (1,v)
      rw [sub_add_cancel]
      rfl
    rw [hEq]
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_snd_le (T (1,v))).trans h1) h2).trans (by linarith only [hL₁,hLarge]))
  · intro p hp v
    let T := fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p
    have hv : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    have hT := (T.le_opNorm (0,v)).trans (mul_le_mul_of_nonneg_right (hNear p hp) (norm_nonneg _))
    rw [hv,one_mul] at hT
    have h := (norm_fst_le (T (0,v))).trans hT
    change |(fderiv ℝ L p (0,v)).1-(fderiv ℝ (referenceRealLift k δ ν ε η μ) p (0,v)).1| ≤ ‖v‖ at h
    rw [referenceRealLift_fderiv] at h
    change |(fderiv ℝ L p (0,v)).1-(4*(k:ℝ)+1)*0| ≤ ‖v‖ at h
    simpa only [mul_zero,sub_zero,one_mul] using h
  · intro p hp v
    let T := fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p
    have hv : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    have hT := (T.le_opNorm (0,v)).trans (mul_le_mul_of_nonneg_right (hNear p hp) (norm_nonneg _))
    rw [hv,one_mul] at hT
    have hB := ((fderiv ℝ G p).le_opNorm (0,v)).trans
      (mul_le_mul_of_nonneg_right (hRef p hp).1 (norm_nonneg _))
    rw [hv] at hB
    have he : (fderiv ℝ L p (0,v)).2=(T (0,v)).2+fderiv ℝ G p (0,v) := by
      unfold T
      rw [referenceRealLift_fderiv]
      change _ = _-fderiv ℝ G p (0,v)+fderiv ℝ G p (0,v)
      rw [sub_add_cancel]
      rfl
    rw [he,add_mul,one_mul]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_snd_le (T (0,v))).trans hT) hB).trans_eq (add_comm _ _))
  · exact fun p hp => (hH p hp).2

/-- Full-volume postcritical loss holds for lifts near the exact
reference in their first derivative, with all-coordinate feedback
permitted, once the actual invariant sheet and inward postcritical
height drift have been supplied. -/
theorem reference_nearby_coupled_postcritical_loss
    (δ ν ε η μ bottom top cutoff d : ℝ) (hd : 0<d) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∀ L : LiftState→LiftState, ContDiff ℝ 2 L →
      (∀ j h : ℤ, ∃ b : LiftState, ∀ p, L (p+deckTranslation j h)=L p+b) →
      (∀ p : LiftState, p.2.2∈Icc bottom top →
        ‖fderiv ℝ L p-fderiv ℝ (referenceRealLift k δ ν ε η μ) p‖≤1) →
      ∀ F : State→State, Continuous F → Semiconj liftProjection L F →
      MapsTo F (physicalWindow bottom top) (physicalWindow bottom top) →
      MapsTo F (physicalWindow bottom top ∩ belowHeight cutoff) (physicalWindow bottom top ∩ belowHeight cutoff) →
      (∀ x∈physicalWindow bottom top, x.1=0 → (F x).1=0) →
      (∀ x∈physicalWindow bottom top, x.1=0 → cutoff≤x.2.2 → (F x).2.2≤x.2.2-d) →
      ∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow bottom top)),
        ∃ N : ℕ, ∀ n≥N, (F^[n]) x∈belowHeight cutoff := by
  obtain ⟨k₀,h⟩ := reference_lift_robust_cone δ ν ε η μ bottom top
  refine ⟨k₀,?_⟩
  intro k hk L hL hDeck hNear F hF hLift hIn hLow hSheet hDown
  obtain ⟨B,H,hCone⟩ := h k hk L hL hDeck hNear
  exact coupled_postcritical_ae_on_band F hF L hL hLift bottom top cutoff d hd hIn hLow hSheet hDown hCone

#print axioms referenceRealLift_semiconj
#print axioms derivative_bounds_on_lift_band
#print axioms reference_lift_robust_cone
#print axioms reference_nearby_coupled_postcritical_loss

end
end BasinCrisis
