import NT.DynamicalSystems.BasinCrisis.NewtonFourierCoefficientModes
import NT.DynamicalSystems.BasinCrisis.NewtonGaugePositiveAngleFamily
import NT.DynamicalSystems.BasinCrisis.PhysicalSlabExtension

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric Finset MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def physicalReadNewtonCLM : NewtonFrameVec →L[ℝ] LiftState :=
  let f := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let s := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)
  ((Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp s))).prod
    ((Complex.reCLM.comp f).prod (Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp s)))

@[simp] theorem physicalReadNewtonCLM_apply (u : NewtonFrameVec) :
    physicalReadNewtonCLM u=physicalReadNewton u := rfl

private theorem complexReferenceRadial_ofReal (z : ℝ) :
    complexReferenceRadial (z:ℂ)=(radial z:ℂ) := by
  have h : complexReferenceRadial (z:ℂ) =
      ((2/Real.sin 1)*((1-Real.cos z)*Real.sin (z+1)):ℝ) := by
    unfold complexReferenceRadial
    push_cast [Complex.ofReal_sin,Complex.ofReal_cos]
    rfl
  rw [h]
  congr 1
  unfold radial
  ring

theorem complexLiteralReference_physical_read (k : ℕ) (δ ε η : ℝ) (p : PhysicalSheetInput) :
    physicalReadNewton (complexLiteralReference (4*(k:ℝ)+1) δ ε η (physicalInputNewton p))=
      physicalReferenceFamily k δ ε η p := by
  rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
  unfold physicalInputNewton complexLiteralReference physicalReadNewton
    physicalReferenceFamily physicalReferenceCenter referenceCenterLift
  dsimp only
  rw [complexReferenceRadial_ofReal]
  simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_div,←Complex.ofReal_one,Complex.ofReal_re]
  ring_nf

private theorem complexLiteralReference_fast_deck (m δ ε η : ℝ) (p : NewtonParameterizedState) :
    complexLiteralReference m δ ε η (p+newtonFastDeck) =
      complexLiteralReference m δ ε η p+(0,(m:ℂ),0) := by
  rcases p with ⟨⟨θ,x,z⟩,μ,ν⟩
  unfold newtonFastDeck complexLiteralReference
  simp only [Prod.mk_add_mk,add_zero]
  have h₁ : 2*(Real.pi:ℂ)*(x+1)=2*(Real.pi:ℂ)*x+2*(Real.pi:ℂ) := by ring
  have h₂ : 2*(2*(Real.pi:ℂ))*(x+1)=2*(2*(Real.pi:ℂ))*x+(2:ℤ)*(2*(Real.pi:ℂ)) := by norm_num; ring
  rw [h₁,h₂,Complex.sin_add_two_pi,Complex.cos_add_two_pi,Complex.sin_add_int_mul_two_pi]
  simp [mul_add]

section Modes

variable {ι : Type*} [Fintype ι]

def complexFourierPerturbation (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : NewtonParameterizedState) : NewtonFrameVec :=
  ∑ i, (c i:ℂ) • (modes i).complex p

def physicalFourierPerturbation (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : PhysicalSheetInput) : LiftState :=
  ∑ i, c i • (modes i).physical p

theorem complexFourierPerturbation_analytic (modes : ι→NewtonFourierMode) (c : ι→ℝ) :
    AnalyticOnNhd ℂ (complexFourierPerturbation modes c) univ := by
  unfold complexFourierPerturbation
  exact Finset.analyticOnNhd_fun_sum _ (fun i _ _ hp =>
    (analyticAt_const (v:=(c i:ℂ))).smul ((modes i).complex_analytic _ hp))

theorem complexFourierPerturbation_deck (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : NewtonParameterizedState) :
    complexFourierPerturbation modes c (p+newtonAmbientDeck)=complexFourierPerturbation modes c p := by
  simp [complexFourierPerturbation,NewtonFourierMode.complex_deck]

theorem complexFourierPerturbation_fast_deck (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : NewtonParameterizedState) :
    complexFourierPerturbation modes c (p+newtonFastDeck)=complexFourierPerturbation modes c p := by
  simp [complexFourierPerturbation,NewtonFourierMode.complex_fast_deck]

theorem complexFourierPerturbation_real (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : NewtonParameterizedState) :
    complexFourierPerturbation modes c (star p)=star (complexFourierPerturbation modes c p) := by
  simp [complexFourierPerturbation,NewtonFourierMode.complex_real,star_sum,star_smul,
    Complex.star_def,Complex.conj_ofReal]

theorem complexFourierPerturbation_physical_read (modes : ι→NewtonFourierMode)
    (c : ι→ℝ) (p : PhysicalSheetInput) :
    physicalReadNewton (complexFourierPerturbation modes c (physicalInputNewton p))=
      physicalFourierPerturbation modes c p := by
  rw [←physicalReadNewtonCLM_apply]
  unfold complexFourierPerturbation physicalFourierPerturbation
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change physicalReadNewtonCLM (c i • (modes i).complex (physicalInputNewton p))=
    c i • (modes i).physical p
  rw [map_smul,physicalReadNewtonCLM_apply,(modes i).physical_eq_read]

def FourierCoefficientAmbient (k : ℕ) (δ ε η : ℝ)
    (modes : ι→NewtonFourierMode) (c : ι→ℝ) : NewtonDeckAmbient :=
  (entireLiteralAmbient (4*(k:ℝ)+1) δ ε η).addPeriodic (complexFourierPerturbation modes c)
    (complexFourierPerturbation_analytic modes c) (fun p _ => complexFourierPerturbation_deck modes c p)

theorem FourierCoefficientAmbient_real (k : ℕ) (δ ε η : ℝ)
    (modes : ι→NewtonFourierMode) (c : ι→ℝ) :
    NewtonAmbientReal (FourierCoefficientAmbient k δ ε η modes c) := by
  apply NewtonDeckAmbient.addPeriodic_real
  · exact literalReferenceDeckAmbient_real _ _ _ _ univ isOpen_univ (mapsTo_univ _ _)
      (fun _ _ => mem_univ _)
  · intro p _
    exact complexFourierPerturbation_real modes c p

def FourierCoefficientLift (k : ℕ) (δ ε η : ℝ)
    (modes : ι→NewtonFourierMode) (c : ι→ℝ) (p : PhysicalSheetInput) : LiftState :=
  physicalReadNewton ((FourierCoefficientAmbient k δ ε η modes c).G (physicalInputNewton p))

theorem FourierCoefficientLift_eq (k : ℕ) (δ ε η : ℝ)
    (modes : ι→NewtonFourierMode) (c : ι→ℝ) :
    FourierCoefficientLift k δ ε η modes c =
      physicalReferenceFamily k δ ε η+physicalFourierPerturbation modes c := by
  funext p
  change physicalReadNewtonCLM (complexLiteralReference (4*(k:ℝ)+1) δ ε η (physicalInputNewton p)+
    complexFourierPerturbation modes c (physicalInputNewton p))=_
  rw [map_add,physicalReadNewtonCLM_apply,physicalReadNewtonCLM_apply,complexLiteralReference_physical_read,
    complexFourierPerturbation_physical_read]
  rfl

theorem FourierCoefficientLift_decks (k : ℕ) (δ ε η : ℝ)
    (modes : ι→NewtonFourierMode) (c : ι→ℝ) :
    (∀ p, FourierCoefficientLift k δ ε η modes c (p+(physicalSheetPhaseDeck,0))=
      FourierCoefficientLift k δ ε η modes c p+(0,1,0)) ∧
    (∀ p, FourierCoefficientLift k δ ε η modes c (p+(0,1))=
      FourierCoefficientLift k δ ε η modes c p+(4*(k:ℝ)+1,0,0)) := by
  constructor
  · intro p
    have he : physicalInputNewton (p+(physicalSheetPhaseDeck,0))=physicalInputNewton p+newtonAmbientDeck := by
      rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
      simp [physicalInputNewton,physicalSheetPhaseDeck,newtonAmbientDeck,newtonTangentUnit,
        Prod.mk_add_mk,Complex.ofReal_add]
    unfold FourierCoefficientLift
    rw [he]
    change physicalReadNewtonCLM (complexLiteralReference (4*(k:ℝ)+1) δ ε η (physicalInputNewton p+newtonAmbientDeck)+
      complexFourierPerturbation modes c (physicalInputNewton p+newtonAmbientDeck))=_
    rw [complexLiteralReference_deck,complexFourierPerturbation_deck,add_right_comm,map_add]
    rfl
  · intro p
    have he : physicalInputNewton (p+(0,1))=physicalInputNewton p+newtonFastDeck := by
      rcases p with ⟨⟨⟨θ,z⟩,μ,ν⟩,x⟩
      simp [physicalInputNewton,newtonFastDeck,Prod.mk_add_mk,Complex.ofReal_add]
    unfold FourierCoefficientLift
    rw [he]
    change physicalReadNewtonCLM (complexLiteralReference (4*(k:ℝ)+1) δ ε η (physicalInputNewton p+newtonFastDeck)+
      complexFourierPerturbation modes c (physicalInputNewton p+newtonFastDeck))=_
    rw [complexLiteralReference_fast_deck,complexFourierPerturbation_fast_deck,add_right_comm,map_add]
    rfl

theorem physicalFourierPerturbation_contDiff (modes : ι→NewtonFourierMode) (c : ι→ℝ) (j : WithTop ℕ∞) :
    ContDiff ℝ j (physicalFourierPerturbation modes c) :=
  ContDiff.sum fun i _ => ((modes i).physical_contDiff j).const_smul (c i)

theorem physicalFourierPerturbation_jet_le (modes : ι→NewtonFourierMode) (c : ι→ℝ)
    (p : PhysicalSheetInput) {j : ℕ} (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (physicalFourierPerturbation modes c) p‖ ≤
      ‖c‖*(∑ i, (modes i).realJetBudget) := by
  unfold physicalFourierPerturbation
  rw [iteratedFDeriv_fun_sum_apply (f:=fun i p => c i • (modes i).physical p)
    (fun i _ => (((modes i).physical_contDiff j).const_smul (c i)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [iteratedFDeriv_const_smul_apply' ((modes i).physical_contDiff j).contDiffAt,norm_smul]
  exact mul_le_mul (norm_le_pi_norm c i) ((modes i).physical_jet_bound p j hj)
    (norm_nonneg _) (norm_nonneg _)

private theorem fourierModes_small_on_compact (modes : ι→NewtonFourierMode)
    {M : Set NewtonParameterizedState} (hM : IsCompact M)
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) :
    ∃ U : Set (ι→ℝ), IsOpen U ∧ 0∈U ∧ ∀ c∈U,
      (∀ p∈M, ‖complexFourierPerturbation modes c p‖ ≤ d) ∧
      ∀ p : PhysicalSheetInput, ∀ j : ℕ, j ≤ 4 →
        ‖iteratedFDeriv ℝ j (physicalFourierPerturbation modes c) p‖ ≤ σ := by
  classical
  have hMode (i : ι) : ∃ B, 0 ≤ B ∧ ∀ p∈M, ‖(modes i).complex p‖ ≤ B := by
    obtain ⟨b,hb⟩ := hM.exists_bound_of_continuousOn (((modes i).complex_analytic).continuousOn.mono (subset_univ _))
    exact ⟨max b 0,le_max_right _ _,fun p hp => (hb p hp).trans (le_max_left _ _)⟩
  choose B hB hBound using hMode
  let b₁ := ∑ i, B i
  let b₂ := ∑ i, (modes i).realJetBudget
  let b := 1+b₁+b₂
  have hb₁ : 0 ≤ b₁ := sum_nonneg fun i _ => hB i
  have hb₂ : 0 ≤ b₂ := sum_nonneg fun i _ => (modes i).realJetBudget_nonneg
  have hb : 0 < b := by dsimp only [b]; positivity
  let h := (min σ d)/b
  have hh : 0 < h := div_pos (lt_min hσ hd) hb
  refine ⟨ball 0 h,isOpen_ball,mem_ball_self hh,fun c hc => ?_⟩
  have hc' : ‖c‖ ≤ h := by
    rw [mem_ball,dist_zero_right] at hc
    exact hc.le
  have hbL : ‖c‖*b ≤ min σ d := (le_div_iff₀ hb).mp hc'
  refine ⟨?_,?_⟩
  · intro p hp
    unfold complexFourierPerturbation
    have h : ‖∑ i, (c i:ℂ) • (modes i).complex p‖ ≤ ‖c‖*b₁ := by
      rw [show ‖c‖*b₁=∑ i, ‖c‖*B i by simp [b₁,mul_sum]]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_smul,Complex.norm_real]
      exact mul_le_mul (norm_le_pi_norm c i) (hBound i p hp) (norm_nonneg _) (norm_nonneg _)
    exact h.trans (((mul_le_mul_of_nonneg_left (by dsimp only [b]; linarith) (norm_nonneg _)).trans hbL).trans
      (min_le_right _ _))
  · intro p j hj
    exact (physicalFourierPerturbation_jet_le modes c p hj).trans
      (((mul_le_mul_of_nonneg_left (by dsimp only [b]; linarith) (norm_nonneg _)).trans hbL).trans
        (min_le_left _ _))

set_option maxHeartbeats 2400000 in
/-- Every coefficient vector in an open ball supplies the same
real and analytic perturbation budgets, and a compact
positive-measure set of actual physical angles. The resulting
gauged Newton trajectories are genuine orbits of the original
physical lifts, whose four-jet errors are controlled at the
same time. -/
theorem open_fourier_family_with_physical_angles
    (modes : ι→NewtonFourierMode) (k : ℕ) (hk : 1 ≤ k)
    {δ ε η a W lo hi s t w τ Dmax σ : ℝ} {n : ℕ} {hw : 0 < w}
    (hε : 0 < ε) (hab : lo < hi) (haW : a < W) (hs : 0 < s) (ht : t < s)
    (hsw : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hτ : 1 < τ) (hn : τ ≤ n) (hMax : 0 < Dmax) (hσ : 0 < σ) :
    let m := 4*(k:ℝ)+1
    ∃ G : NewtonGaugeCoordinates m δ, ∃ U : Set (ι→ℝ), IsOpen U ∧ 0∈U ∧
      ∃ l u γ ρ D : ℝ, lo < l ∧ l < u ∧ u < hi ∧ 0 < γ ∧ 0 < ρ ∧ 0 < D ∧ D ≤ Dmax ∧
        ∀ c∈U, let A := FourierCoefficientAmbient k δ ε η modes c
          let B := G.transport A
          let L := FourierCoefficientLift k δ ε η modes c
          let S := Icc l u ∩ diophantineAngles γ τ
          ContDiff ℝ 4 L ∧
          (∀ p, ∀ j : ℕ, j ≤ 4 →
            ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ) ∧
          (∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0)) ∧
          (∀ p, L (p+(0,1))=L p+(m,0,0)) ∧
          ∃ F : NewtonPairedAngleFamily B s w m 0 ε ρ D hw S,
            IsCompact (F.physicalAngle '' S) ∧ 0 < volume (F.physicalAngle '' S) ∧
            ∀ α (hα : α∈S), let x := F.traces α hα
              (∃ r C σ₁ σ₂ : ℝ, ∃ tube : NewtonLiteralTubeData B a α m 0 ε r C σ₁ σ₂ ρ D,
                x.ScaledGeometry tube
                  ((newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter) ht
                  (by dsimp [m]; exact_mod_cast (show 3 ≤ 4*k+1 by omega))) ∧
              ∀ θ : ℝ,
                let p (z : ℝ) := readGaugePhysicalInput
                  (complexReferenceGauge m δ (x.limit.tracePath (z:ℂ)))
                physicalSheetMap L (p θ)=p (θ+α) := by
  dsimp only
  let m : ℝ := 4*(k:ℝ)+1
  have hm : 3 ≤ m := by
    dsimp [m]
    exact_mod_cast (show 3 ≤ 4*k+1 by omega)
  obtain ⟨G,K,hK,hKsrc,l,u,γ,ρ,D,d,hl,hlu,hu,hγ,hρ,hD,hDmax,hd,hFamily⟩ :=
    gauged_positive_angle_family_on_original_sup (hw:=hw) (δ:=δ) (η:=η) hm hε hab haW hs ht hsw
      hOuter hτ hn hMax
  let T := complexReferenceGauge m δ
  have hM : IsCompact (T '' K) := hK.image_of_continuousOn (G.phase_analytic.continuousOn.mono hKsrc)
  obtain ⟨U,hU,hU₀,hCoeff⟩ := fourierModes_small_on_compact modes hM hσ hd
  refine ⟨G,U,hU,hU₀,l,u,γ,ρ,D,hl,hlu,hu,hγ,hρ,hD,hDmax,?_⟩
  intro c hc
  let A := FourierCoefficientAmbient k δ ε η modes c
  let B := G.transport A
  let L := FourierCoefficientLift k δ ε η modes c
  have hReal := FourierCoefficientAmbient_real k δ ε η modes c
  have hDeck : ∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube := by
    intro p
    exact iff_of_true (mem_univ _) (mem_univ _)
  obtain ⟨hSup,hJets⟩ := hCoeff c hc
  have hClose (p : NewtonParameterizedState) (hp : p∈K) :
      ‖A.G (T p)-complexLiteralReference m δ ε η (T p)‖ ≤ d := by
    change ‖complexLiteralReference m δ ε η (T p)+complexFourierPerturbation modes c (T p)-
      complexLiteralReference m δ ε η (T p)‖ ≤ d
    rw [add_sub_cancel_left]
    exact hSup _ (mem_image_of_mem T hp)
  obtain ⟨F,hFc,hFpos,hGeom⟩ := hFamily A hReal hDeck (fun _ _ => mem_univ _) hClose
  have hL : L=physicalReferenceFamily k δ ε η+physicalFourierPerturbation modes c :=
    FourierCoefficientLift_eq k δ ε η modes c
  have hL4 : ContDiff ℝ 4 L :=
    hL.symm ▸ (physicalReferenceFamily_contDiff k δ ε η 4).add
      (physicalFourierPerturbation_contDiff modes c 4)
  have hLjets (p : PhysicalSheetInput) (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (L-physicalReferenceFamily k δ ε η) p‖ ≤ σ := by
    rw [hL,add_sub_cancel_left]
    exact hJets p j hj
  have hLDeck := FourierCoefficientLift_decks k δ ε η modes c
  refine ⟨hL4,hLjets,hLDeck.1,hLDeck.2,F,hFc,hFpos,?_⟩
  intro α hα
  obtain ⟨hGeom₀,hTrace⟩ := hGeom α hα
  refine ⟨hGeom₀,?_⟩
  obtain ⟨r,C,σ₁,σ₂,tube,hGeometry⟩ := hGeom₀
  obtain ⟨Y,hRealLimit,_,_,hBConj,_,_,_,_,_⟩ := hGeometry
  let x := F.traces α hα
  have hsa : s ≤ a := (newtonMesh_lower s (show 0 < 6*w/5 by positivity) 0).le.trans hOuter
  exact G.original_physical_orbit Y hs hRealLimit
    (x.limit.tracePath_mem_tube tube.jets hsa tube.room x.room) hBConj L (fun _ _ => rfl)

end Modes

#print axioms complexLiteralReference_physical_read
#print axioms FourierCoefficientAmbient_real
#print axioms FourierCoefficientLift_decks
#print axioms physicalFourierPerturbation_jet_le
#print axioms open_fourier_family_with_physical_angles

end
end CoupledNewtonData
end BasinCrisis
