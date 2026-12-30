import NT.DynamicalSystems.BasinCrisis.PhysicalSheetReferenceJets
import NT.DynamicalSystems.BasinCrisis.InvariantSheetBoundedOrbit

namespace BasinCrisis

open Set Function Real
open scoped BoundedContinuousFunction

noncomputable section

/-- The physical output stays in the order (horizontal, angle, height);
the domain of the graph transform adjoins the unchanged parameters. -/
def physicalSheetForwardCenter (L : PhysicalSheetInput→LiftState) (p : PhysicalSheetInput) :
    PhysicalSheetCenter :=
  ((L p).2,p.1.2)

def physicalSheetHorizontalResidual (k : ℕ) (L : PhysicalSheetInput→LiftState)
    (p : PhysicalSheetInput) : ℝ :=
  (L p).1 - (4*(k:ℝ)+1)*p.2

def physicalSheetMap (L : PhysicalSheetInput→LiftState) (p : PhysicalSheetInput) :
    PhysicalSheetInput :=
  (physicalSheetForwardCenter L p,(L p).1)

def physicalSheetPack (p : LiftState) (params : ℝ×ℝ) : PhysicalSheetInput :=
  ((p.2,params),p.1)

theorem physicalSheetMap_contDiff {n : WithTop ℕ∞} {L : PhysicalSheetInput→LiftState}
    (hL : ContDiff ℝ n L) : ContDiff ℝ n (physicalSheetMap L) := by
  unfold physicalSheetMap physicalSheetForwardCenter
  fun_prop

private theorem physical_sheet_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {B : ℝ} (hf : Differentiable ℝ f)
    (hB : ∀ p, ‖iteratedFDeriv ℝ 1 f p‖ ≤ B) (p q : E) :
    ‖f p-f q‖ ≤ B*‖p-q‖ := by
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x _ => by simpa only [norm_iteratedFDeriv_one] using hB x) (mem_univ q) (mem_univ p)

private theorem physicalSheet_expanding_bounds
    (k : ℕ) (L : PhysicalSheetInput→LiftState) (hL : ContDiff ℝ 4 L)
    {ρ B : ℝ} (hρ : ρ ≤ 1)
    (hP : ∀ p, ‖iteratedFDeriv ℝ 1 (physicalSheetHorizontalResidual k L) p‖ ≤ ρ)
    (hY : ∀ p, ‖iteratedFDeriv ℝ 1 (physicalSheetForwardCenter L) p‖ ≤ B) :
    ExpandingSheetBounds (fun x z => (L (z,x)).1) (fun x z => physicalSheetForwardCenter L (z,x))
      (4*(k:ℝ)) ρ B := by
  have hPd : Differentiable ℝ (physicalSheetHorizontalResidual k L) := by
    unfold physicalSheetHorizontalResidual
    have h := hL.differentiable (by norm_num)
    fun_prop
  have hYd : Differentiable ℝ (physicalSheetForwardCenter L) := by
    unfold physicalSheetForwardCenter
    have h := hL.differentiable (by norm_num)
    fun_prop
  have hp := physical_sheet_norm_sub_le hPd hP
  have hy := physical_sheet_norm_sub_le hYd hY
  have hhor (z : PhysicalSheetCenter) (x y : ℝ) :
      ‖((z,x) : PhysicalSheetInput)-(z,y)‖=|x-y| := by
    change max ‖z-z‖ ‖x-y‖ = _
    rw [sub_self,norm_zero,Real.norm_eq_abs,max_eq_right (abs_nonneg (x-y))]
  have hcen (x : ℝ) (z z' : PhysicalSheetCenter) :
      ‖((z,x) : PhysicalSheetInput)-(z',x)‖=dist z z' := by
    change max ‖z-z'‖ ‖x-x‖ = _
    simp only [sub_self,norm_zero,max_eq_left (norm_nonneg _),dist_eq_norm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z x y hxy
    have hp' := hp (z,y) (z,x)
    rw [hhor,abs_of_nonneg (sub_nonneg.mpr hxy),Real.norm_eq_abs] at hp'
    unfold physicalSheetHorizontalResidual at hp'
    have hh := (abs_le.mp hp').1
    have hmul := mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr hxy)
    dsimp only at hh
    linarith
  · intro x z z'
    have hp' := hp (z,x) (z',x)
    rw [hcen,Real.norm_eq_abs] at hp'
    unfold physicalSheetHorizontalResidual at hp'
    simpa only [sub_sub_sub_cancel_right] using hp'
  · intro x y z
    simpa only [hhor,dist_eq_norm] using hy (z,x) (z,y)
  · intro x z z'
    simpa only [hcen,dist_eq_norm] using hy (z,x) (z',x)
  · intro z
    have h := hL.continuous
    fun_prop

structure PhysicalSmoothZeroSheet (L : PhysicalSheetInput→LiftState) (w τ : ℝ) where
  graph : PhysicalSheetCenter →ᵇ ℝ
  small : SmallSheet graph 0 w τ
  smooth : ContDiff ℝ 3 (graph : PhysicalSheetCenter→ℝ)
  jet_bound : ∀ z (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (graph : PhysicalSheetCenter→ℝ) z‖ ≤ w
  invariant : ∀ z, (physicalSheetMap L (z,graph z)).2 = graph (physicalSheetMap L (z,graph z)).1
  transverse_secant : ∃ c : ℝ, 1 < c ∧ ∀ (z : PhysicalSheetCenter) (x y : ℝ), x ≤ y →
    c*(y-x) ≤ (sheetCoordinateMap (physicalSheetMap L) graph (z,y)).2 -
      (sheetCoordinateMap (physicalSheetMap L) graph (z,x)).2
  captures : ∀ (p : ℕ→PhysicalSheetInput) (C : ℝ),
    (∀ n, p (n+1) = physicalSheetMap L (p n)) →
    (∀ n, |(p n).2| ≤ C) → ∀ n, (p n).2 = graph (p n).1

/-- An actual perturbed physical lift, with joint four-jet bounds
relative to the literal reference lift, has a smooth zero branch.
The threshold uses no estimate on the horizontal expansion inside
the reference center jets. Neither perturbation is required to be
independent of any state or parameter coordinate. -/
theorem physical_smooth_zero_sheet (δ ε η : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (L : PhysicalSheetInput→LiftState) (w τ ρ : ℝ),
      ContDiff ℝ 4 L → 0 < w → w ≤ 1 → 0 ≤ τ → τ ≤ 1 → 0 ≤ ρ → ρ ≤ w → ρ ≤ τ →
      (∀ (p : PhysicalSheetInput) (n : ℕ), n ≤ 4 →
        ‖iteratedFDeriv ℝ n (physicalSheetHorizontalResidual k L) p‖ ≤ ρ) →
      (∀ (p : PhysicalSheetInput) (n : ℕ), 1 ≤ n → n ≤ 4 →
        ‖iteratedFDeriv ℝ n (physicalSheetForwardCenter L - physicalReferenceCenter δ ε η) p‖ ≤ ρ) →
      Nonempty (PhysicalSmoothZeroSheet L w τ) := by
  obtain ⟨B0,hB0,hRef⟩ := physicalReferenceCenter_four_jet_bound δ ε η
  let B := B0+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let R := max (24*(24*B)^4+24) (max (8*(B+1)) (2*(2+B)))
  obtain ⟨K,hK⟩ := exists_nat_gt R
  refine ⟨K,fun k hk L w τ ρ hL hw hw1 ht ht1 hr hrw hrt hP hDiff => ?_⟩
  have hR : R ≤ 4*(k:ℝ) := by
    have hkc : (K:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have hkn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    exact hK.le.trans (by linarith)
  let P := physicalSheetHorizontalResidual k L
  let Y := physicalSheetForwardCenter L
  let Λ : ℝ := 4*(k:ℝ)+1
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  have hr1 := hrw.trans hw1
  have hD : ContDiff ℝ 4 (physicalSheetForwardCenter L - physicalReferenceCenter δ ε η) :=
    (show ContDiff ℝ 4 (physicalSheetForwardCenter L) by unfold physicalSheetForwardCenter; fun_prop).sub
      (physicalReferenceCenter_contDiff δ ε η 4)
  have hY : ContDiff ℝ 4 Y := by
    unfold Y physicalSheetForwardCenter
    fun_prop
  have hYjet (p : PhysicalSheetInput) (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) :
      ‖iteratedFDeriv ℝ n Y p‖ ≤ B := by
    let V := physicalReferenceCenter δ ε η
    have eqn : Y = (Y - V) + V := (sub_add_cancel _ _).symm
    have hd : ContDiff ℝ n (Y-V) := hD.of_le (by exact_mod_cast hn4)
    have hv : ContDiff ℝ n V := physicalReferenceCenter_contDiff δ ε η _
    rw [eqn,iteratedFDeriv_add hd hv,Pi.add_apply]
    apply (norm_add_le _ _).trans
    exact (add_le_add (hDiff p n hn hn4) (hRef p n hn hn4)).trans (by dsimp [B]; linarith)
  have hPc : ContDiff ℝ 4 P := by unfold P physicalSheetHorizontalResidual; fun_prop
  have hExp0 := physicalSheet_expanding_bounds k L hL hr1
    (fun p => hP p 1 (by decide)) (fun p => hYjet p 1 (by decide) (by decide))
  have idX (x : ℝ) (z : PhysicalSheetCenter) : Λ*x+P (z,x)=(L (z,x)).1 := by
    dsimp [Λ,P,physicalSheetHorizontalResidual]
    ring
  have hExp : ExpandingSheetBounds (fun x z => Λ*x+P (z,x)) (fun x z => Y (z,x))
      (4*(k:ℝ)) ρ B := by simpa only [idX] using hExp0
  have hA : 24*(24*B)^4+24 ≤ 4*(k:ℝ) := (le_max_left _ _).trans hR
  have hΓ : 8*(B+1) ≤ 4*(k:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have h2 : 2*(2+B) ≤ 4*(k:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have htB : τ*B ≤ B := mul_le_of_le_one_left (by linarith) ht1
  have hDom : 24*w*(24*B)^4+24*ρ ≤ Λ*w := by
    have hh := mul_le_mul_of_nonneg_right hA hw.le
    have hwk : 0 ≤ w := hw.le
    dsimp [Λ]
    nlinarith only [hh, hwk, hrw]
  have hCon : 2*(1+τ*B+ρ) ≤ Λ := by dsimp [Λ]; linarith
  obtain ⟨g,hg,hgc,he,hgJet⟩ := explicit_invariant_sheet_c3 P Y hΛ hw hw1 hB hr hDom hCon
    hExp (show 0 ≤ B by linarith) hΓ hrt ht ht1 hrw
    (fun z => by simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hP (z,0) 0 (by decide))
    hPc hY (fun p _ n hn => hP p n hn) (fun p _ n => hYjet p n)
  have he' (z : PhysicalSheetCenter) : (L (z,g z)).1 = g (Y (z,g z)) := by
    simpa only [idX] using he z
  have hpGap : 1 < 4*(k:ℝ)-τ*B := by linarith
  refine ⟨⟨g,hg,hgc,hgJet,he',⟨4*(k:ℝ)-τ*B,hpGap,?_⟩,?_⟩⟩
  · intro z x y hxy
    have hm := hExp0.residual_mono (k:=0) hg ht z (x:=x+g z) (y:=y+g z)
      (by linarith)
    simpa only [sheetResidual,sub_zero,add_sub_add_right_eq_sub,sheetCoordinateMap,
      sheetZeroCoords,sheetGraphCoords,Function.comp_apply,physicalSheetMap] using hm
  intro p C hp hBnd
  have hzero (z : PhysicalSheetCenter) :
      sheetResidual (fun x z => (L (z,x)).1) (fun x z => physicalSheetForwardCenter L (z,x))
        0 g z (g z)=0 := by
    change (L (z,g z)).1 - 0 - g (Y (z,g z))=0
    rw [sub_zero,he',sub_self]
  apply hExp0.bounded_orbit_on_sheet hg ht hpGap hzero (fun n => (p n).2) (fun n => (p n).1)
  · intro n
    simpa only [physicalSheetMap,sub_zero] using congrArg Prod.snd (hp n)
  · intro n
    simpa only [physicalSheetMap] using congrArg Prod.fst (hp n)
  · simpa only [sub_zero] using hBnd

/-- A bounded physical circle with the stated lifted rotation law
lies on the same sheet at its actual pair of parameter values. -/
theorem PhysicalSmoothZeroSheet.contains_rotating_circle {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ) (K : ℝ→LiftState) (params : ℝ×ℝ) (α C : ℝ)
    (hK : ∀ θ, L (physicalSheetPack (K θ) params)=K (θ+α))
    (hBound : ∀ θ, |(K θ).1| ≤ C) (θ : ℝ) :
    (K θ).1 = s.graph ((K θ).2,params) := by
  let p (n : ℕ) := physicalSheetPack (K (θ+n*α)) params
  have hp (n : ℕ) : p (n+1)=physicalSheetMap L (p n) := by
    have e : θ+((n+1:ℕ):ℝ)*α=θ+(n:ℝ)*α+α := by push_cast; ring
    simp only [p,e,physicalSheetMap,physicalSheetForwardCenter,← hK]
    rfl
  have he := s.captures p C hp (fun n => hBound (θ+n*α)) 0
  simpa only [p, Nat.cast_zero, zero_mul, add_zero, physicalSheetPack] using he

theorem PhysicalSmoothZeroSheet.straightened {L : PhysicalSheetInput→LiftState}
    {w τ : ℝ} (s : PhysicalSmoothZeroSheet L w τ) (hL : ContDiff ℝ 3 L) :
    ContDiff ℝ 3 (sheetCoordinateMap (physicalSheetMap L) s.graph) ∧
      (∀ z, (sheetCoordinateMap (physicalSheetMap L) s.graph (z,0)).2=0) ∧
      (∀ z u, (fderiv ℝ (sheetCoordinateMap (physicalSheetMap L) s.graph) (z,0) (u,0)).2=0) := by
  have hF := physicalSheetMap_contDiff hL
  exact ⟨sheetCoordinateMap_contDiff hF s.smooth, sheetCoordinateMap_invariant_zero s.invariant,
    sheetCoordinateMap_center_derivative_zero (hF.differentiable (by norm_num))
      (s.smooth.differentiable (by norm_num)) s.invariant⟩

#print axioms physical_smooth_zero_sheet
#print axioms PhysicalSmoothZeroSheet.contains_rotating_circle
#print axioms PhysicalSmoothZeroSheet.straightened

end
end BasinCrisis
