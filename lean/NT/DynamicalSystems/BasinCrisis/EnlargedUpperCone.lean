import NT.DynamicalSystems.BasinCrisis.StableGraphSliceVolume

namespace BasinCrisis

open Real Set Function
open scoped Topology BasinCrisis

noncomputable section

def liftHeightBand (lo hi : ℝ) : Set LiftState :=
  {p | p.2.2∈Icc lo hi}

theorem liftHeightBand_convex (lo hi : ℝ) : Convex ℝ (liftHeightBand lo hi) := by
  rw [show liftHeightBand lo hi=(univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc lo hi) by
    ext p; simp [liftHeightBand]]
  exact convex_univ.prod (convex_univ.prod (convex_Icc _ _))

private theorem clamp_lift_height {p : LiftState} {σ : ℝ} (hσ : 0≤σ)
    (hp : p∈liftHeightBand (-σ) (highTop+σ)) :
    ∃ q∈liftHeightBand 0 highTop, ‖p-q‖≤σ := by
  have hh : (0:ℝ)≤highTop := by norm_num
  let z := min highTop (max 0 p.2.2)
  let q : LiftState := (p.1,p.2.1,z)
  have hz : z∈Icc (0:ℝ) highTop := ⟨le_min hh (le_max_left _ _),min_le_left _ _⟩
  refine ⟨q,hz,?_⟩
  have hNorm : ‖p-q‖=|p.2.2-z| := by
    change max ‖p.1-p.1‖ (max ‖p.2.1-p.2.1‖ ‖p.2.2-z‖)=_
    rw [sub_self,sub_self,norm_zero,max_eq_right (norm_nonneg _),max_eq_right (norm_nonneg _),
      Real.norm_eq_abs]
  rw [hNorm]
  change p.2.2∈Icc (-σ) (highTop+σ) at hp
  rcases le_or_gt p.2.2 0 with h|h
  · dsimp [z]
    rw [max_eq_left h,min_eq_right hh,sub_zero,abs_of_nonpos h]
    linarith only [hp.1]
  · dsimp [z]
    rw [max_eq_right h.le]
    rcases le_or_gt p.2.2 highTop with h'|h'
    · rw [min_eq_right h',sub_self,abs_zero]
      exact hσ
    · rw [min_eq_left h'.le,abs_of_nonneg (sub_nonneg.mpr h'.le)]
      linarith only [hp.2]

set_option maxHeartbeats 1400000 in
/-- Cone room on the invariant upper band persists on a
slightly larger height strip. Only the original upper-band
comparison is required; the new margin comes from the
periodic Hessian bound of the actual lift. -/
theorem enlarged_upper_cone (L : LiftState→LiftState) (hL : ContDiff ℝ 2 L)
    (hDeck : LiftDeckEquivariant L) {Λ A B H₀ : ℝ}
    (hJet : HorizontalConeJetBounds L (liftHeightBand 0 highTop) Λ A B H₀)
    (hA : A≤1) (hB : 1≤B) (hRoom : 8*(B+1)≤Λ)
    (hC : ∀ q∈liftHeightBand 0 highTop, ‖(fderiv ℝ L q (1,0)).2‖≤B) :
    ∃ σ M H : ℝ, 0<σ ∧ 1≤M ∧
      HorizontalConeJetBounds L (liftHeightBand (-σ) (highTop+σ)) (Λ-1) (A+1) (B+1) H ∧
      2*((A+1)+(B+1))≤Λ-1 ∧
      ∀ q∈liftHeightBand (-σ) (highTop+σ), ‖fderiv ℝ L q‖≤M := by
  obtain ⟨M,H,hM,hH,hMax⟩ := derivative_bounds_on_lift_band L hL hDeck (-1) (highTop+1)
  let σ := min 1 (1/(H+1))
  have hDen : 0<H+1 := by positivity
  have hσ : 0<σ := lt_min zero_lt_one (div_pos zero_lt_one hDen)
  have hσ₁ : σ≤1 := min_le_left _ _
  have hσH : H*σ≤1 := by
    have hh : σ≤1/(H+1) := min_le_right _ _
    have hp := (le_div_iff₀ hDen).mp hh
    linarith only [hp,hσ]
  let S := liftHeightBand (-σ) (highTop+σ)
  let S₁ := liftHeightBand (-1) (highTop+1)
  have hSub : S⊆S₁ := by
    intro p hp
    exact ⟨by linarith only [hσ₁,hp.1],by linarith only [hσ₁,hp.2]⟩
  have hS₁ : Convex ℝ S₁ := liftHeightBand_convex _ _
  have hLarge : 1<Λ-1 := by linarith only [hRoom,hB]
  have hRoom' : 2*((A+1)+(B+1))≤Λ-1 := by linarith only [hA,hB,hRoom]
  have hHess (p : LiftState) (hp : p∈S) :
      ‖fderiv ℝ (fderiv ℝ L) p‖≤H := (hMax p (hSub hp)).2
  have hDiff : Differentiable ℝ (fderiv ℝ L) :=
    (hL.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable_one
  have hNear (p : LiftState) (hp : p∈S) :
      ∃ q∈liftHeightBand 0 highTop, ‖fderiv ℝ L p-fderiv ℝ L q‖≤1 := by
    obtain ⟨q,hq,hDist⟩ := clamp_lift_height hσ.le hp
    have hq₁ : q∈S₁ := ⟨by linarith only [hq.1],by linarith only [hq.2]⟩
    refine ⟨q,hq,?_⟩
    have hh := hS₁.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hDiff t)
      (fun t ht => (hMax t ht).2) hq₁ (hSub hp)
    exact hh.trans ((mul_le_mul_of_nonneg_left hDist hH).trans hσH)
  refine ⟨σ,max 1 M,H,hσ,le_max_left _ _,?_,hRoom',fun q hq => (hMax q (hSub hq)).1.trans (le_max_right _ _)⟩
  refine ⟨hLarge,by linarith only [hJet.horizontalCross_nonneg],by linarith only [hB],hH,?_,?_,?_,?_,?_,hHess⟩
  · have hh := (le_of_lt hLarge : (1:ℝ)≤Λ-1)
    have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hh)
    rw [mul_one,←pow_two] at hh'
    linarith only [hRoom',hh',hLarge]
  · intro p hp v hv
    obtain ⟨q,hq,hpq⟩ := hNear p hp
    have h := (fderiv ℝ L p-fderiv ℝ L q).le_opNorm (1,v)
    have hNorm : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    rw [hNorm,mul_one] at h
    have hFst := (norm_fst_le ((fderiv ℝ L p-fderiv ℝ L q) (1,v))).trans (h.trans hpq)
    change |(fderiv ℝ L p (1,v)).1-(fderiv ℝ L q (1,v)).1|≤1 at hFst
    linarith only [(abs_le.mp hFst).1,hJet.expansion q hq v hv]
  · intro p hp v hv
    obtain ⟨q,hq,hpq⟩ := hNear p hp
    let D := fderiv ℝ L p
    let E := fderiv ℝ L q
    have hNorm : ‖((1:ℝ),v)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hv]
    have he := (D-E).le_opNorm (1,v)
    rw [hNorm,mul_one] at he
    have hDiff' : ‖(D (1,v)).2-(E (1,v)).2‖≤1 :=
      (norm_snd_le ((D-E) (1,v))).trans (he.trans hpq)
    have hFst : |(D (1,v)).1-(E (1,v)).1|≤1 :=
      (norm_fst_le ((D-E) (1,v))).trans (he.trans hpq)
    have hv₀ : ‖(E (0,v)).2‖≤B :=
      (hJet.centerBlock q hq v).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (zero_le_one.trans hB))
    have hCe : ‖(E (1,v)).2‖≤2*B := by
      have heq : E (1,v)=E (1,0)+E (0,v) := by
        rw [←E.map_add]
        simp
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith only [hC q hq,hv₀])
    have hCe' := norm_add_le ((D (1,v)).2-(E (1,v)).2) (E (1,v)).2
    rw [sub_add_cancel] at hCe'
    have hExp : Λ≤(E (1,v)).1 := hJet.expansion q hq v hv
    change ‖(D (1,v)).2‖≤(D (1,v)).1
    linarith only [hCe,hDiff',hCe',hExp,(abs_le.mp hFst).1,hRoom,hB]
  · intro p hp v
    obtain ⟨q,hq,hpq⟩ := hNear p hp
    let D := fderiv ℝ L p
    let E := fderiv ℝ L q
    have hNorm : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    have he := (D-E).le_opNorm (0,v)
    rw [hNorm] at he
    have hMul := mul_le_mul_of_nonneg_right hpq (norm_nonneg v)
    rw [one_mul] at hMul
    have hF : |(D (0,v)).1-(E (0,v)).1|≤‖v‖ :=
      (norm_fst_le ((D-E) (0,v))).trans (he.trans hMul)
    change |(D (0,v)).1|≤(A+1)*‖v‖
    have hh := abs_add_le ((D (0,v)).1-(E (0,v)).1) (E (0,v)).1
    rw [sub_add_cancel] at hh
    linarith only [hh,hF,hJet.horizontalCross q hq v]
  · intro p hp v
    obtain ⟨q,hq,hpq⟩ := hNear p hp
    let D := fderiv ℝ L p
    let E := fderiv ℝ L q
    have hNorm : ‖((0:ℝ),v)‖=‖v‖ := by rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    have he := (D-E).le_opNorm (0,v)
    rw [hNorm] at he
    have hMul := mul_le_mul_of_nonneg_right hpq (norm_nonneg v)
    rw [one_mul] at hMul
    have hZ : ‖(D (0,v)).2-(E (0,v)).2‖≤‖v‖ :=
      (norm_snd_le ((D-E) (0,v))).trans (he.trans hMul)
    change ‖(D (0,v)).2‖≤(B+1)*‖v‖
    have hh := norm_add_le ((D (0,v)).2-(E (0,v)).2) (E (0,v)).2
    rw [sub_add_cancel] at hh
    linarith only [hh,hZ,hJet.centerBlock q hq v]

#print axioms liftHeightBand_convex
#print axioms enlarged_upper_cone

end
end BasinCrisis
