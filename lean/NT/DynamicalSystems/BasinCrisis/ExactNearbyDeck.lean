import NT.DynamicalSystems.BasinCrisis.ExpandingSheetTransform

namespace BasinCrisis

open Real Set Function Filter
open scoped Topology BasinCrisis

noncomputable section

/-- A bounded difference from the reference on the entire
lift band fixes all deck displacements, not just the
physical map obtained after projection. -/
theorem nearby_lift_exact_deck {L : LiftState→LiftState} (hDeck : LiftDeckEquivariant L)
    {k : ℕ} {δ ν ε η μ r : ℝ}
    (hNear : ∀ p : LiftState, p.2.2∈Icc 0 highTop →
      ‖L p-referenceRealLift k δ ν ε η μ p‖≤r)
    (j l : ℤ) (p : LiftState) :
    L (p+deckTranslation j l)=L p+((4*(k:ℝ)+1)*(j:ℝ),((l:ℝ),0)) := by
  let R := referenceRealLift k δ ν ε η μ
  let d := deckTranslation j l
  let b₀ : LiftState := ((4*(k:ℝ)+1)*(j:ℝ),((l:ℝ),0))
  obtain ⟨b,hb⟩ := hDeck j l
  have hL (q : LiftState) (n : ℕ) : L (q+n • d)=L q+n • b := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [succ_nsmul,←add_assoc,hb,hn,add_assoc,succ_nsmul]
  have hRstep (q : LiftState) : R (q+d)=R q+b₀ :=
    referenceRealLift_deck k δ ν ε η μ j l q
  have hR (q : LiftState) (n : ℕ) : R (q+n • d)=R q+n • b₀ := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [succ_nsmul,←add_assoc,hRstep,hn,add_assoc,succ_nsmul]
  let o : LiftState := 0
  have hMem (n : ℕ) : (o+n • d).2.2∈Icc 0 highTop := by
    change (0+(n • (d.2.2:ℝ)))∈Icc 0 highTop
    simp [d,deckTranslation,highTop]
  have hBound (n : ℕ) : (n:ℝ)*‖b-b₀‖≤2*r := by
    have h0 := hNear o (by change (0:ℝ)∈Icc 0 highTop; norm_num)
    have hh := hNear (o+n • d) (hMem n)
    change ‖L (o+n • d)-R (o+n • d)‖≤r at hh
    change ‖L o-R o‖≤r at h0
    have hn : n • (b-b₀)=(L (o+n • d)-R (o+n • d))-(L o-R o) := by
      rw [hL,hR,nsmul_sub]
      abel
    calc
      (n:ℝ)*‖b-b₀‖ = ‖n • (b-b₀)‖ := by
        rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ _ := by rw [hn]; exact (norm_sub_le _ _).trans (by linarith only [hh,h0])
  have he : b=b₀ := by
    by_contra hne
    have hPos : 0<‖b-b₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (2*r/‖b-b₀‖)
    exact ((div_lt_iff₀ hPos).mp hn).not_ge (hBound n)
  exact (hb p).trans (by rw [he])

#print axioms nearby_lift_exact_deck

end
end BasinCrisis
