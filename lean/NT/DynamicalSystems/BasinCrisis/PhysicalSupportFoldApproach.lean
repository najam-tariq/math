import NT.DynamicalSystems.BasinCrisis.PrecriticalCentreCore
import NT.DynamicalSystems.BasinCrisis.PhysicalSupportCenterContact

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section

/-- A centre orbit in the selected support must eventually reach
the shrinking positive fold region. The extra M*d in the cap
absorbs one-step overshoot below the outer square-root bracket. -/
theorem precritical_support_positive_fold_piece
    {L : LiftState→LiftState} {degree : ℤ} (hL : ExactPhysicalDeck L degree)
    {l : ℝ→ℝ} (hl : Periodic l 1)
    (hTrap : MapsTo (quotientPhysicalLift L) (movingUpperBand l) (movingUpperBand l))
    (hAxis : ∀ θ z, z∈Icc (-2:ℝ) 2 → (L (0,θ,z)).1=0)
    {S : Set State} (hS : S ⊆ movingUpperBand l) (hComp : IsCompact S)
    (hInv : MapsTo (quotientPhysicalLift L) S S)
    (hNe : ∃ p∈S, p.1=0)
    {r d c M a : ℝ} (hd : 0<d) (hc : 0<c) (hM : 0<M) (ha : 0<a)
    (hOuter : PostcriticalOuterMargins L r a)
    (hLocal : ∀ θ z : ℝ, z∈Icc 0 r → (L (0,θ,z)).2.2≤z+M*d-(c/2)*z^2)
    (hBr : Real.sqrt (4*M/c)*Real.sqrt d≤r) :
    let Q := Real.sqrt (4*M/c)*Real.sqrt d + M*d
    let K := S ∩ quotientCentreStrip 0 Q
    K.Nonempty ∧ MapsTo (quotientPhysicalLift L) K K ∧
      ∀ p∈K, dist p (contact p.2.1)≤Q := by
  dsimp only
  let F := quotientPhysicalLift L
  let B := Real.sqrt (4*M/c)*Real.sqrt d
  let Q := B+M*d
  let K := S ∩ quotientCentreStrip 0 Q
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hB2 : B^2=(4*M/c)*d := by
    dsimp only [B]
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hd.le]
  have hBc : (c/2)*B^2=2*M*d := by
    rw [hB2]
    field_simp [hc.ne']; ring
  have hMd : 0<M*d := mul_pos hM hd
  have hHigh : highTop≤(2:ℝ) := by norm_num
  have hband₀ {p : State} (hp : p∈movingUpperBand l) (h0 : p.1=0) :
      p∈quotientCentreStrip 0 highTop := by
    refine ⟨h0,?_⟩
    rcases p with ⟨x,θ,z⟩
    change x=0 at h0
    subst x
    change movingBarrierShiftQuotient l (0,θ,z)∈upperBand at hp
    rwa [movingBarrierShift_axis hl] at hp
  have hAll : MapsTo F (quotientCentreStrip 0 highTop) (quotientCentreStrip 0 highTop) := by
    intro p hp
    have hpB : p∈movingUpperBand l := quotientCentreStrip_subset_movingUpper hl le_rfl le_rfl hp
    exact hband₀ (hTrap hpB)
      (quotientPhysicalLift_axis_invariant hL hAxis p
        ⟨(by norm_num : (-2:ℝ)≤0).trans hp.2.1,hp.2.2.trans hHigh⟩ hp.1)
  have hDrop {p : State} (hp : p∈quotientCentreStrip 0 highTop) (hBp : B≤p.2.2) :
      (F p).2.2≤p.2.2-min a (M*d) := by
    obtain ⟨θ,hθ⟩ := liftProjection_axis_representative p hp.1
    have he : (F p).2.2=(L (0,θ,p.2.2)).2.2 := by
      exact (congrArg (fun q : State => (F q).2.2) hθ.symm).trans
        ((congrArg (fun q : State => q.2.2) (quotientPhysicalLift_semiconj hL (0,θ,p.2.2))).symm)
    rw [he]
    by_cases hR : p.2.2≤r
    · have hh := hLocal θ p.2.2 ⟨hp.2.1,hR⟩
      have hQ₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₀ hBp 2) (by positivity : 0≤c/2)
      linarith only [hh,hQ₂,hBc,min_le_right a (M*d)]
    · have hpz : p.2.2∈Icc lowTop (2:ℝ) := ⟨(by norm_num : lowTop≤0).trans hp.2.1,hp.2.2.trans hHigh⟩
      have hh := hOuter.centre_down θ p.2.2 hpz ((le_of_not_ge hR).trans (le_abs_self _))
      linarith only [hh,min_le_left a (M*d)]
  obtain ⟨p,hp,hp0⟩ := hNe
  have hpb := hband₀ (hS hp) hp0
  have hNeK : K.Nonempty := by
    have hCS : IsCompact (S ∩ quotientCentreStrip 0 highTop) :=
      hComp.inter_right (quotientCentreStrip_compact 0 highTop).isClosed
    obtain ⟨q,⟨hq,hqb⟩,hMin⟩ := hCS.exists_isMinOn ⟨p,hp,hpb⟩
      (continuous_snd.snd : Continuous (fun q : State => q.2.2)).continuousOn
    have hSmall : q.2.2 < B := by
      by_contra! h
      have hqMin : q.2.2≤(F q).2.2 := hMin ⟨hInv hq,hAll hqb⟩
      exact ((hDrop hqb h).trans_lt (sub_lt_self _ (lt_min ha hMd))).not_ge hqMin
    exact ⟨q,hq,hqb.1,hqb.2.1,hSmall.le.trans (le_add_of_nonneg_right hMd.le)⟩
  have hMaps : MapsTo F K K := by
    intro x hx
    have hxb := hband₀ (hS hx.1) hx.2.1
    have hfx := hAll hxb
    refine ⟨hInv hx.1,hfx.1,hfx.2.1,?_⟩
    by_cases hB : B≤x.2.2
    · exact (hDrop hxb hB).trans ((sub_le_self _ (lt_min ha hMd).le).trans hx.2.2.2)
    · obtain ⟨θ,hθ⟩ := liftProjection_axis_representative x hxb.1
      have he : (F x).2.2=(L (0,θ,x.2.2)).2.2 := by
        calc
          _ = (F (liftProjection (0,θ,x.2.2))).2.2 := congrArg (fun q : State => (F q).2.2) hθ.symm
          _ = _ := (congrArg (fun q : State => q.2.2) (quotientPhysicalLift_semiconj hL (0,θ,x.2.2))).symm
      rw [he]
      have hz := (le_of_not_ge hB)
      have hh := hLocal θ x.2.2 ⟨hxb.2.1,hz.trans hBr⟩
      change (L (0,θ,x.2.2)).2.2≤B+M*d
      nlinarith only [hh,hz,mul_nonneg (half_pos hc).le (sq_nonneg x.2.2)]
  refine ⟨hNeK,hMaps,?_⟩
  intro p hp
  obtain ⟨h0,hz⟩ := hp.2
  change max (dist p.1 0) (max (dist p.2.1 p.2.1) (dist p.2.2 0))≤Q
  rw [h0,dist_self,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
  simpa only [max_eq_right hz.1] using hz.2

/-- A continuous family with these shrinking forward invariant
pieces in its selected supports brings the supports themselves
to every phase of the critical contact circle. -/
theorem precritical_selected_support_approaches_contact
    (F : ℕ→C(State,State)) {F₀ : C(State,State)} (hF : Tendsto F atTop (𝓝 F₀))
    {α : ℝ} (hα : Irrational α) (hRot : ∀ θ, F₀ (contact θ)=contact (θ+(α:Circle)))
    (m : ℕ→ProbabilityMeasure State) (Q : ℕ→ℝ) (hQ : Tendsto Q atTop (𝓝 0))
    (hPiece : ∀ n, let K := (m n : Measure State).support ∩ quotientCentreStrip 0 (Q n)
      K.Nonempty ∧ MapsTo (F n) K K ∧ ∀ p∈K, dist p (contact p.2.1)≤Q n) :
    ∀ (θ : Circle) (ε : ℝ), 0<ε →
      ∀ᶠ n in atTop, ∃ p∈(m n : Measure State).support, dist p (contact θ)<ε := by
  let K (n : ℕ) := (m n : Measure State).support ∩ quotientCentreStrip 0 (Q n)
  have hc : Continuous contact := by unfold contact; fun_prop
  intro θ ε hε
  have ht := neutral_circle_approached_by_invariant_pieces F hF contact hc hα hRot K
    (fun n => (hPiece n).1) (fun n => (hPiece n).2.1)
    Q hQ (fun n p hp => ⟨p.2.1,(hPiece n).2.2 p hp⟩) θ ε hε
  filter_upwards [ht] with n hn
  obtain ⟨p,hp,hp'⟩ := hn
  exact ⟨p,hp.1,hp'⟩

#print axioms precritical_support_positive_fold_piece
#print axioms precritical_selected_support_approaches_contact

end
end BasinCrisis
