import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone

namespace BasinCrisis

open Set Filter Function MeasureTheory Real
open scoped Topology ENNReal
noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

def feedbackIncrement (p : LiftState) : LiftState :=
  (sin (2*Real.pi*p.1)*p.2.2,(p.2.2,sin (2*Real.pi*p.2.1)))

def feedbackRealLift (k : ℕ) (δ ν ε η μ κ : ℝ) (p : LiftState) : LiftState :=
  referenceRealLift k δ ν ε η μ p+κ • feedbackIncrement p

def feedbackPhysicalMap (k : ℕ) (δ ν ε η μ κ : ℝ) (p : State) : State :=
  let w := reference k δ ν ε η μ p
  (w.1+((κ*sin1 p.1*p.2.2:ℝ):Circle),w.2.1+((κ*p.2.2:ℝ):Circle),w.2.2+κ*sin1 p.2.1)

private theorem feedbackIncrement_contDiff : ContDiff ℝ 2 feedbackIncrement := by
  unfold feedbackIncrement
  fun_prop

private theorem feedbackIncrement_periodic (j h : ℤ) (p : LiftState) :
    feedbackIncrement (p+deckTranslation j h)=feedbackIncrement p := by
  have hs (x : ℝ) (k : ℤ) : sin (2*Real.pi*(x+(k:ℝ)))=sin (2*Real.pi*x) := by
    rw [show 2*Real.pi*(x+(k:ℝ))=2*Real.pi*x+(k:ℝ)*(2*Real.pi) by ring,sin_add_int_mul_two_pi]
  unfold feedbackIncrement deckTranslation
  simp only [Prod.fst_add,Prod.snd_add,add_zero,hs]

theorem feedbackLift_semiconj (k : ℕ) (δ ν ε η μ κ : ℝ) :
    Semiconj liftProjection (feedbackRealLift k δ ν ε η μ κ) (feedbackPhysicalMap k δ ν ε η μ κ) := by
  intro p
  have hw := referenceRealLift_semiconj k δ ν ε η μ p
  rcases p with ⟨x,θ,z⟩
  let R := referenceRealLift k δ ν ε η μ (x,θ,z)
  have hX := congrArg Prod.fst hw
  have hθ := congrArg (fun p : State => p.2.1) hw
  have hZ := congrArg (fun p : State => p.2.2) hw
  change (R.1:Circle) = (reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).1 at hX
  change (R.2.1:Circle) = (reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).2.1 at hθ
  change R.2.2 = (reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).2.2 at hZ
  apply Prod.ext
  · change ((R.1+κ*(sin (2*Real.pi*x)*z):ℝ):Circle)=
      ((reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).1)+((κ*sin1 (x:Circle)*z:ℝ):Circle)
    simp only [AddCircle.coe_add,hX,sin1_coe_all,mul_assoc]
  · apply Prod.ext
    · change ((R.2.1+κ*z:ℝ):Circle)=
        ((reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).2.1)+((κ*z:ℝ):Circle)
      rw [AddCircle.coe_add,hθ]
    · change R.2.2+κ*sin (2*Real.pi*θ)=
        ((reference k δ ν ε η μ ((x:Circle),(θ:Circle),z)).2.2)+κ*sin1 (θ:Circle)
      rw [hZ,sin1_coe_all]

private theorem feedbackRealLift_contDiff (k : ℕ) (δ ν ε η μ κ : ℝ) :
    ContDiff ℝ 2 (feedbackRealLift k δ ν ε η μ κ) := by
  have href : ContDiff ℝ 2 (referenceRealLift k δ ν ε η μ) := by
    unfold referenceRealLift
    exact (contDiff_const.mul contDiff_fst).prodMk (referenceCenterLift_contDiff δ ν ε η μ)
  exact href.add ((contDiff_const : ContDiff ℝ 2 (fun _ : LiftState => κ)).smul
    feedbackIncrement_contDiff)

private theorem feedbackPhysicalMap_continuous (k : ℕ) (δ ν ε η μ κ : ℝ) :
    Continuous (feedbackPhysicalMap k δ ν ε η μ κ) := by
  let R := reference k δ ν ε η μ
  have hR : Continuous R := reference_continuous k δ ν ε η μ
  let hq := AddCircle.continuous_mk' (p := (1:ℝ))
  have hX : Continuous (fun x : State => ((κ*sin1 x.1*x.2.2:ℝ):Circle)) :=
    hq.comp ((continuous_const.mul (sin1_continuous.comp continuous_fst)).mul (continuous_snd.comp continuous_snd))
  have hθ : Continuous (fun x : State => ((κ*x.2.2:ℝ):Circle)) :=
    hq.comp (continuous_const.mul (continuous_snd.comp continuous_snd))
  have hZ : Continuous (fun x : State => κ*sin1 x.2.1) :=
    continuous_const.mul (sin1_continuous.comp (continuous_fst.comp continuous_snd))
  exact (hR.fst.add hX).prodMk ((hR.snd.fst.add hθ).prodMk (hR.snd.snd.add hZ))

private theorem feedback_height_effective (k : ℕ) (δ ν ε η μ κ : ℝ)
    (hε : 0<ε) (p : State) :
    (feedbackPhysicalMap k δ ν ε η μ κ p).2.2=
      realHeight ε η (μ-κ/ε*sin1 p.2.1) p.1 p.2.2 := by
  unfold feedbackPhysicalMap reference realHeight
  dsimp only
  field_simp [hε.ne']
  <;> ring

/-- A concrete family with genuine feedback in the expanding and
angle coordinates still loses the high basin almost everywhere
after the reference threshold. This verifies the postcritical
branch of the mechanism; it does not assert neutral persistence
or an upper SRB component for arbitrary perturbations. -/
theorem explicit_feedback_postcritical_loss {ε η ρ μ : ℝ}
    (P : GoodParameters ε η ρ) (hμ : 0<μ) (hμρ : μ<ρ) (δ ν : ℝ) :
    ∃ (κ₀ : ℝ) (k₀ : ℕ), 0<κ₀ ∧ ∀ k≥k₀, ∀ κ∈Ioo 0 κ₀,
      ∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow bottom 2)),
        ∃ N : ℕ, ∀ n≥N,
          (((feedbackPhysicalMap k δ ν ε η μ κ)^[n]) x)∈belowHeight lowTop := by
  obtain ⟨A,_,hA,_,hBound⟩ := derivative_bounds_on_lift_band feedbackIncrement feedbackIncrement_contDiff
    (fun j h => ⟨0,fun p => (feedbackIncrement_periodic j h p).trans (add_zero _).symm⟩) bottom 2
  have hε := P.positive_step
  let κ₀ := min (1/(A+1)) (ε*min (μ/2) (ρ-μ))
  have hκ₀ : 0<κ₀ := lt_min (by positivity) (mul_pos hε (lt_min (half_pos hμ) (sub_pos.mpr hμρ)))
  have hd : 0<ε*(μ/2) := mul_pos hε (half_pos hμ)
  obtain ⟨k₀,hLoss⟩ := reference_nearby_coupled_postcritical_loss δ ν ε η μ bottom 2 lowTop (ε*(μ/2)) hd
  refine ⟨κ₀,k₀,hκ₀,?_⟩
  intro k hk κ hκ
  let L := feedbackRealLift k δ ν ε η μ κ
  let F := feedbackPhysicalMap k δ ν ε η μ κ
  have hκμ : κ ≤ ε*(μ/2) :=
    hκ.2.le.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le))
  have hκGap : κ ≤ ε*(ρ-μ) :=
    hκ.2.le.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le))
  have hPar (θ : Circle) : |μ-κ/ε*sin1 θ| ≤ ρ := by
    have hS : |sin1 θ| ≤ 1 := by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [sin1_coe_all]
      exact abs_sin_le_one _
    have hl : κ/ε ≤ ρ-μ := (div_le_iff₀ hε).2 (by simpa [mul_comm] using hκGap)
    have hkε : 0 ≤ κ/ε := div_nonneg hκ.1.le hε.le
    have hMul : |κ/ε*sin1 θ| ≤ κ/ε := by
      rw [abs_mul,abs_of_nonneg hkε]
      exact (mul_le_mul_of_nonneg_left hS hkε).trans_eq (mul_one _)
    exact (abs_sub _ _).trans (by rw [abs_of_pos hμ]; linarith only [hl,hMul])
  have hRefD (p : LiftState) :
      fderiv ℝ L p - fderiv ℝ (referenceRealLift k δ ν ε η μ) p=κ • fderiv ℝ feedbackIncrement p := by
    have hR : Differentiable ℝ (referenceRealLift k δ ν ε η μ) := by
      unfold referenceRealLift
      exact ((differentiable_const (4*(k:ℝ)+1)).mul differentiable_fst).prodMk
        ((referenceCenterLift_contDiff δ ν ε η μ).differentiable (by norm_num))
    have hI := feedbackIncrement_contDiff.differentiable (by norm_num) p
    have he := ((hR p).hasFDerivAt.add (hI.hasFDerivAt.const_smul κ)).fderiv
    change fderiv ℝ L p=_ at he
    rw [he,add_sub_cancel_left]
  refine hLoss k hk L (feedbackRealLift_contDiff k δ ν ε η μ κ) ?_ ?_
    F (feedbackPhysicalMap_continuous k δ ν ε η μ κ)
    (feedbackLift_semiconj k δ ν ε η μ κ) ?_ ?_ ?_ ?_
  · intro j l
    refine ⟨(((4*(k:ℝ)+1)*(j:ℝ)),((l:ℝ),0)),?_⟩
    intro p
    have hRef := referenceCenterLift_equivariant δ ν ε η μ j l p
    unfold L feedbackRealLift
    rw [feedbackIncrement_periodic]
    have hA : referenceRealLift k δ ν ε η μ (p+deckTranslation j l)=
        referenceRealLift k δ ν ε η μ p+((4*(k:ℝ)+1)*(j:ℝ),((l:ℝ),0)) := by
      apply Prod.ext
      · simp only [referenceRealLift,deckTranslation,Prod.fst_add,mul_add]
      · exact hRef
    rw [hA]
    abel
  · intro p hp
    rw [hRefD,norm_smul,Real.norm_eq_abs,abs_of_pos hκ.1]
    have hκ' : κ ≤ 1/(A+1) := hκ.2.le.trans (min_le_left _ _)
    have hκA : κ*(A+1) ≤ 1 := (le_div_iff₀ (by positivity)).1 hκ'
    exact (mul_le_mul_of_nonneg_left (hBound p hp).1 hκ.1.le).trans (by
      rw [mul_add,mul_one] at hκA
      linarith only [hκA,hκ.1])
  · intro p hp
    have hh := P.midPhysical_strict (k:=k) (δ:=δ) (ν:=ν) (hPar p.2.1) hp
    change (F p).2.2∈Icc bottom 2
    rw [feedback_height_effective k δ ν ε η μ κ hε]
    exact Ioo_subset_Icc_self hh
  · intro p hp
    have hh := P.low_strict (k:=k) (δ:=δ) (ν:=ν) (hPar p.2.1)
      (show p∈lowBand from ⟨hp.1.1,hp.2.le⟩)
    have he : (F p).2.2∈Ioo bottom lowTop := by
      rw [feedback_height_effective k δ ν ε η μ κ hε]
      exact hh
    exact ⟨⟨he.1.le,(he.2.trans (by norm_num)).le⟩,he.2⟩
  · intro p _ hp
    change (4*k+1) • p.1+((κ*sin1 p.1*p.2.2:ℝ):Circle)=0
    simp only [hp,sin1_zero,mul_zero,zero_mul,AddCircle.coe_zero,nsmul_zero,add_zero]
  · intro p hp hx hz
    change realHeight ε η μ p.1 p.2.2+κ*sin1 p.2.1 ≤ p.2.2-ε*(μ/2)
    rw [hx]
    have hRad := radial_nonneg_upper ⟨hz,hp.2⟩
    have hs : sin1 p.2.1 ≤ 1 := by
      obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective p.2.1
      rw [←ht,sin1_coe_all]
      exact Real.sin_le_one _
    have hv := mul_le_mul_of_nonneg_left hs hκ.1.le
    have hR := mul_nonneg hε.le hRad
    unfold realHeight
    rw [forcing_zero]
    linarith only [hκμ,hv,hR]

#print axioms feedbackLift_semiconj
#print axioms explicit_feedback_postcritical_loss

end
end BasinCrisis
