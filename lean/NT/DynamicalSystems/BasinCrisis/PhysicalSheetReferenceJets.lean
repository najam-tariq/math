import NT.DynamicalSystems.BasinCrisis.ReferenceLiftRobustCone
import NT.DynamicalSystems.BasinCrisis.SmoothInvariantSheetCoordinates

namespace BasinCrisis

open Real Set Function
open scoped BoundedContinuousFunction

noncomputable section

/-- The center coordinates are angle, height, and the two passive
parameters (height parameter first, angular parameter second). -/
abbrev PhysicalSheetCenter := (ℝ×ℝ) × (ℝ×ℝ)
abbrev PhysicalSheetInput := PhysicalSheetCenter × ℝ

/-- Augment the exact reference center with its unchanged physical
parameters. The degree of horizontal expansion does not enter. -/
def physicalReferenceCenter (δ ε η : ℝ) (p : PhysicalSheetInput) : PhysicalSheetCenter :=
  (referenceCenterLift δ p.1.2.2 ε η p.1.2.1 (p.2,p.1.1),p.1.2)

theorem physicalReferenceCenter_contDiff (δ ε η : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (physicalReferenceCenter δ ε η) := by
  unfold physicalReferenceCenter referenceCenterLift radial
  fun_prop

theorem positive_iteratedFDeriv_translation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {n : ℕ} (hf : ContDiff ℝ n f) (hn : n ≠ 0)
    {a : E} {b : F} (h : ∀ p, f (p+a)=f p+b) (p : E) :
    iteratedFDeriv ℝ n f (p+a)=iteratedFDeriv ℝ n f p := by
  rw [← iteratedFDeriv_comp_add_right]
  have he : (fun x => f (x+a)) = f + fun _ => b := funext h
  rw [he,iteratedFDeriv_add hf contDiff_const,iteratedFDeriv_const_of_ne hn]
  simp

private theorem radial_two_pi_shift (h : ℝ) (j : ℤ) :
    radial (h+(j:ℝ)*(2*Real.pi))=radial h := by
  unfold radial
  rw [cos_add_int_mul_two_pi,show h+(j:ℝ)*(2*Real.pi)+1=h+1+(j:ℝ)*(2*Real.pi) by ring,
    sin_add_int_mul_two_pi]

theorem physicalReferenceCenter_shift (δ ε η : ℝ) (i j l : ℤ) (m n : ℝ)
    (p : PhysicalSheetInput) :
    physicalReferenceCenter δ ε η (p+((((j:ℝ),(l:ℝ)*(2*Real.pi)),(m,n)),(i:ℝ))) =
      physicalReferenceCenter δ ε η p + (((j+n,(l:ℝ)*(2*Real.pi)-ε*m),(m,n))) := by
  have hh (v u a b : ℝ) :
      referenceCenterLift δ (u+n) ε η (v+m) (p.2+a,(p.1.1.1+b,p.1.1.2+(l:ℝ)*(2*Real.pi))) =
        referenceCenterLift δ u ε η v (p.2+a,(p.1.1.1+b,p.1.1.2)) +
          (n,(l:ℝ)*(2*Real.pi)-ε*m) := by
    unfold referenceCenterLift
    simp only [radial_two_pi_shift]
    congr 1 <;> ring
  change
    (referenceCenterLift δ (p.1.2.2+n) ε η (p.1.2.1+m)
      (p.2+(i:ℝ),(p.1.1.1+(j:ℝ),p.1.1.2+(l:ℝ)*(2*Real.pi))),p.1.2+(m,n)) =
    (referenceCenterLift δ p.1.2.2 ε η p.1.2.1 (p.2,p.1.1) +
      ((j:ℝ)+n,(l:ℝ)*(2*Real.pi)-ε*m),p.1.2+(m,n))
  rw [hh]
  have he := referenceCenterLift_equivariant δ p.1.2.2 ε η p.1.2.1 i j (p.2,p.1.1)
  have hcoords : (p.2,p.1.1)+deckTranslation i j =
      (p.2+(i:ℝ),(p.1.1.1+(j:ℝ),p.1.1.2)) := by
    change (p.2+(i:ℝ),(p.1.1.1+(j:ℝ),p.1.1.2+0)) = _
    rw [add_zero]
  rw [hcoords] at he
  rw [he,add_assoc]
  simp [Prod.mk_add_mk]

private theorem physicalReferenceCenter_jet_bound
    (δ ε η : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∃ B : ℝ, ∀ p : PhysicalSheetInput,
      ‖iteratedFDeriv ℝ n (physicalReferenceCenter δ ε η) p‖ ≤ B := by
  let K : Set PhysicalSheetInput :=
    ((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (2*Real.pi)) ×ˢ {(0,0)}) ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton).prod isCompact_Icc
  have hc := (physicalReferenceCenter_contDiff δ ε η n).continuous_iteratedFDeriv (le_refl _)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B,fun p => ?_⟩
  let x := p.2
  let θ := p.1.1.1
  let h := p.1.1.2
  let i := ⌊x⌋
  let j := ⌊θ⌋
  let l := ⌊h/(2*Real.pi)⌋
  let q : PhysicalSheetInput := (((Int.fract θ,Int.fract (h/(2*Real.pi))*(2*Real.pi)),(0,0)),Int.fract x)
  have hπ : 0 < 2*Real.pi := by positivity
  have hh : Int.fract (h/(2*Real.pi))*(2*Real.pi) + (l:ℝ)*(2*Real.pi)=h := by
    rw [← add_mul]
    simp only [l,Int.fract,sub_add_cancel]
    exact div_mul_cancel₀ _ hπ.ne'
  have hq : q ∈ K :=
    ⟨⟨⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      ⟨mul_nonneg (Int.fract_nonneg _) hπ.le,
        mul_le_of_le_one_left hπ.le (Int.fract_lt_one _).le⟩⟩,rfl⟩,
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩
  have hTrans : q+((((j:ℝ),(l:ℝ)*(2*Real.pi)),p.1.2),(i:ℝ))=p := by
    change (((Int.fract θ+(j:ℝ),Int.fract (h/(2*Real.pi))*(2*Real.pi)+(l:ℝ)*(2*Real.pi)),
      (0,0)+p.1.2),Int.fract x+(i:ℝ)) = p
    rw [hh]
    simp only [j,i,Int.fract,sub_add_cancel,show ((0,0):ℝ×ℝ)=0 by rfl,zero_add,x,θ,h]
  rw [← hTrans,positive_iteratedFDeriv_translation (physicalReferenceCenter_contDiff δ ε η n) hn
    (physicalReferenceCenter_shift δ ε η i j l p.1.2.1 p.1.2.2) q]
  exact hB q hq

/-- One constant bounds all the positive jets used by the smooth
sheet construction, uniformly in both passive parameters. -/
theorem physicalReferenceCenter_four_jet_bound (δ ε η : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : PhysicalSheetInput) (n : ℕ), 1 ≤ n → n ≤ 4 →
      ‖iteratedFDeriv ℝ n (physicalReferenceCenter δ ε η) p‖ ≤ B := by
  obtain ⟨B1,h1⟩ := physicalReferenceCenter_jet_bound δ ε η 1 (by decide)
  obtain ⟨B2,h2⟩ := physicalReferenceCenter_jet_bound δ ε η 2 (by decide)
  obtain ⟨B3,h3⟩ := physicalReferenceCenter_jet_bound δ ε η 3 (by decide)
  obtain ⟨B4,h4⟩ := physicalReferenceCenter_jet_bound δ ε η 4 (by decide)
  refine ⟨max 1 (max (max B1 B2) (max B3 B4)),le_max_left _ _,fun p n hl hu => ?_⟩
  interval_cases n
  · exact (h1 p).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h2 p).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (h3 p).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (h4 p).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

#print axioms positive_iteratedFDeriv_translation
#print axioms physicalReferenceCenter_four_jet_bound

end
end BasinCrisis
