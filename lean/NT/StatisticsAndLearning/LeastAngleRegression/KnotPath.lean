import NT.StatisticsAndLearning.LeastAngleRegression.ExactPath

namespace LastLasso

noncomputable section

structure KnotBounds (t : Four) : Prop where
  base : LocalBounds t
  minusPos : 0<knotMinus t
  minusHi : knotMinus t<1/5
  plusLo : 9/10<knotPlus t
  plusHi : knotPlus t<11/10
  exitLo : 3/2<knotE t

theorem knotBounds {t : Four} (h : Near t) : KnotBounds t := by
  have hb := localBounds h
  refine ⟨hb,?_,?_,?_,?_,?_⟩ <;>
    simp only [knotMinus,knotPlus,knotE,q,qp] <;>
    linarith only [hb.l₁,hb.u₁,hb.l₂,hb.u₂,hb.l₃,hb.u₃,hb.l₄,hb.u₄]

private theorem negative_b4 (t : Four) (lam : ℝ) :
    fullB4 t lam (-1)=10*(lam-knotMinus t) := by
  unfold fullB4 knotMinus
  ring

private theorem positive_b4 (t : Four) (lam : ℝ) :
    fullB4 t lam 1=(5/3:ℝ)*(lam-knotPlus t) := by
  unfold fullB4 knotPlus
  ring

private theorem positive_b3 (t : Four) (lam : ℝ) :
    fullFit t lam 1 2=(4/3:ℝ)*(knotC t-lam) := by
  change t 2-lam-(1/5:ℝ)*fullB4 t lam 1=_
  rw [positive_b4]
  unfold knotC
  ring

private theorem b4_124_at_C (t : Four) :
    b4_124 t (knotC t)=(5/3:ℝ)*(knotC t-knotPlus t) := by
  unfold b4_124 knotC knotPlus q qp
  ring

private theorem b4_124_delta (t : Four) (lam : ℝ) :
    b4_124 t lam=b4_124 t (knotC t)+(5/7:ℝ)*(lam-knotC t) := by
  unfold b4_124
  ring

private theorem r3_124 (t : Four) (lam : ℝ) :
    t 2-(1/5:ℝ)*b4_124 t lam=knotC t-(1/7:ℝ)*(lam-knotC t) := by
  rw [b4_124_delta,b4_124_at_C]
  unfold knotC
  ring

private theorem exit_b2 (t : Four) (lam : ℝ) :
    fit124 t lam 1=(10/7:ℝ)*(knotE t-lam) := by
  change t 1-lam-(3/5:ℝ)*b4_124 t lam=_
  unfold b4_124 knotE
  ring

private theorem fit124_diff (t : Four) (lam : ℝ) :
    fit124 t lam 0=fit124 t lam 1+t 0-t 1 := by
  change t 0-lam-(3/5:ℝ)*b4_124 t lam=t 1-lam-(3/5:ℝ)*b4_124 t lam+t 0-t 1
  ring

private theorem size012 {b : Four} (h0 : 0<b 0) (h1 : 0<b 1) (h2 : 0<b 2) :
    3≤modelSize b :=
  size_ge_three (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) h0.ne' h1.ne' h2.ne'

private theorem size013 {b : Four} (h0 : 0<b 0) (h1 : 0<b 1) (h3 : 0<b 3) :
    3≤modelSize b :=
  size_ge_three (i:=0) (j:=1) (k:=3) (by decide) (by decide) (by decide) h0.ne' h1.ne' h3.ne'

private theorem negative_segment {t : Four} (B : KnotBounds t) {lam : ℝ}
    (hl : 0≤lam) (hm : lam≤knotMinus t) :
    GramKKT t lam (fullFit t lam (-1)) ∧ 3≤modelSize (fullFit t lam (-1)) := by
  have hz : fullB4 t lam (-1)≤0 := by rw [negative_b4]; linarith only [hm]
  have h0 : 0<fullFit t lam (-1) 0 := by
    change 0<t 0-lam-(3/5:ℝ)*fullB4 t lam (-1)
    linarith only [B.base.l₁,B.minusHi,hm,hz]
  have h1 : 0<fullFit t lam (-1) 1 := by
    change 0<t 1-lam-(3/5:ℝ)*fullB4 t lam (-1)
    linarith only [B.base.l₂,B.minusHi,hm,hz]
  have h2 : 0<fullFit t lam (-1) 2 := by
    change 0<t 2-lam-(1/5:ℝ)*fullB4 t lam (-1)
    linarith only [B.base.l₃,B.minusHi,hm,hz]
  refine ⟨fullNegative_kkt t lam hl ?_ hz,size012 h0 h1 h2⟩
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact h2.le

private theorem triple123_segment {t : Four} (B : KnotBounds t) {lam : ℝ}
    (hm : knotMinus t≤lam) (hp : lam≤knotPlus t) (ht : lam≤t 2) :
    GramKKT t lam (fit123 t lam) := by
  refine fit123_kkt t lam (B.minusPos.le.trans hm) ?_ ?_
  · intro i
    fin_cases i
    · change 0≤t 0-lam
      linarith only [B.base.l₁,B.plusHi,hp]
    · change 0≤t 1-lam
      linarith only [B.base.l₂,B.plusHi,hp]
    · exact sub_nonneg.mpr ht
  · apply abs_le.mpr
    constructor
    · unfold knotMinus at hm
      linarith only [hm]
    · unfold knotPlus at hp
      linarith only [hp]

private theorem triple123_early {t : Four} (B : KnotBounds t) {lam : ℝ}
    (hm : knotMinus t≤lam) (hp : lam≤knotPlus t) (ht : lam<t 2) :
    GramKKT t lam (fit123 t lam) ∧ 3≤modelSize (fit123 t lam) := by
  refine ⟨triple123_segment B hm hp ht.le,size012 ?_ ?_ ?_⟩
  · change 0<t 0-lam
    linarith only [B.base.l₁,B.plusHi,hp]
  · change 0<t 1-lam
    linarith only [B.base.l₂,B.plusHi,hp]
  · exact sub_pos.mpr ht

private theorem positive_segment {t : Four} (B : KnotBounds t) (hside : knotPlus t<t 2) {lam : ℝ}
    (hp : knotPlus t≤lam) (hc : lam≤knotC t) :
    GramKKT t lam (fullFit t lam 1) ∧ 3≤modelSize (fullFit t lam 1) := by
  have hCt : knotC t<t 2 := by unfold knotC; linarith only [hside]
  have hz : 0≤fullB4 t lam 1 := by rw [positive_b4]; linarith only [hp]
  have hzHi : fullB4 t lam 1<1/3 := by
    rw [positive_b4]
    linarith only [hc,hCt,B.base.u₃,B.plusLo]
  have h0 : 0<fullFit t lam 1 0 := by
    change 0<t 0-lam-(3/5:ℝ)*fullB4 t lam 1
    linarith only [B.base.l₁,B.base.u₃,hc,hCt,hzHi]
  have h1 : 0<fullFit t lam 1 1 := by
    change 0<t 1-lam-(3/5:ℝ)*fullB4 t lam 1
    linarith only [B.base.l₂,B.base.u₃,hc,hCt,hzHi]
  have h2 : 0≤fullFit t lam 1 2 := by rw [positive_b3]; linarith only [hc]
  refine ⟨fullPositive_kkt t lam (by linarith only [hp,B.plusLo]) ?_ hz,?_⟩
  · intro i
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact h2
  · rcases hp.lt_or_eq with hlt | he
    · apply size013 h0 h1
      change 0<fullB4 t lam 1
      rw [positive_b4]
      linarith only [hlt]
    · apply size012 h0 h1
      rw [positive_b3,← he]
      unfold knotC
      linarith only [hside]

private theorem triple124_data {t : Four} (B : KnotBounds t) (hside : knotPlus t<t 2) {lam : ℝ}
    (hc : knotC t≤lam) (he : lam≤knotE t) :
    GramKKT t lam (fit124 t lam) ∧ 0<fit124 t lam 0 ∧ 0<b4_124 t lam := by
  have hCplus : knotPlus t<knotC t := by unfold knotC; linarith only [hside]
  have hz : 0<b4_124 t lam := by
    rw [b4_124_delta,b4_124_at_C]
    linarith only [hCplus,hc]
  have h2 : 0≤fit124 t lam 1 := by rw [exit_b2]; linarith only [he]
  have h1 : 0<fit124 t lam 0 := by
    rw [fit124_diff]
    linarith only [h2,B.base.l₁,B.base.u₂]
  have hl : 0≤lam := by linarith only [B.plusLo,hCplus,hc]
  refine ⟨fit124_kkt t lam hl h1.le h2 hz.le ?_,h1,hz⟩
  rw [r3_124,abs_le]
  constructor <;> linarith only [B.plusLo,hCplus,hc]

def noReturnFit (t : Four) : Four := ![t 0-t 2,t 1-t 2,0,0]

def returnFit (t : Four) : Four := ![t 0-t 1,0,0,b4_124 t (knotE t)]

private theorem fit123_at_selected (t : Four) : fit123 t (t 2)=noReturnFit t := by
  funext i
  fin_cases i <;> simp [fit123,noReturnFit]

private theorem fit124_at_exit (t : Four) : fit124 t (knotE t)=returnFit t := by
  have hb : fit124 t (knotE t) 1=0 := by rw [exit_b2,sub_self,mul_zero]
  funext i
  fin_cases i
  · change fit124 t (knotE t) (0:Fin 4) = t 0-t 1
    rw [fit124_diff,hb,zero_add]
  · exact hb
  · rfl
  · rfl

/-- At the selected penalty the explicit coefficients have size two;
at every smaller nonnegative penalty a verified fit has at least three
active coefficients. This is the backwards-path definition in the source. -/
structure FirstTwoGram (t : Four) (scale : ℝ) (b : Four) : Prop where
  nonneg : 0≤scale
  kkt : GramKKT t scale b
  size : modelSize b=2
  before : ∀ lam, 0≤lam → lam<scale → ∃ u, GramKKT t lam u ∧ 3≤modelSize u

theorem lastTwo_noReturn {t : Four} (h : Near t) (hside : t 2<knotPlus t) :
    FirstTwoGram t (t 2) (noReturnFit t) := by
  let B := knotBounds h
  have hm : knotMinus t<t 2 := by linarith only [B.minusHi,B.base.l₃]
  refine ⟨by linarith only [B.base.l₃],?_,?_,?_⟩
  · rw [← fit123_at_selected]
    exact triple123_segment B hm.le hside.le le_rfl
  · apply size_two_of_two (i:=0) (j:=1) (by decide)
    intro k
    have h0 : t 0-t 2≠0 := by linarith only [B.base.l₁,B.base.u₃]
    have h1 : t 1-t 2≠0 := by linarith only [B.base.l₂,B.base.u₃]
    fin_cases k
    · simpa [noReturnFit] using h0
    · simpa [noReturnFit] using h1
    · change (0:ℝ)≠0 ↔ (2:Fin 4)=0 ∨ (2:Fin 4)=1; norm_num <;> decide
    · change (0:ℝ)≠0 ↔ (3:Fin 4)=0 ∨ (3:Fin 4)=1; norm_num <;> decide
  · intro lam hl hlt
    by_cases hn : lam≤knotMinus t
    · exact ⟨_,negative_segment B hl hn⟩
    · exact ⟨_,triple123_early B (le_of_lt (lt_of_not_ge hn)) (hlt.trans hside).le hlt⟩

theorem lastTwo_return {t : Four} (h : Near t) (hside : knotPlus t<t 2) :
    FirstTwoGram t (knotE t) (returnFit t) := by
  let B := knotBounds h
  have hC : knotC t<t 2 := by unfold knotC; linarith only [hside]
  have hCE : knotC t<knotE t := by linarith only [hC,B.base.u₃,B.exitLo]
  have hx := triple124_data B hside hCE.le le_rfl
  refine ⟨by linarith only [B.exitLo],?_,?_,?_⟩
  · rw [← fit124_at_exit]
    exact hx.1
  · apply size_two_of_two (i:=0) (j:=3) (by decide)
    intro j
    have h0 : t 0-t 1≠0 := by linarith only [B.base.l₁,B.base.u₂]
    fin_cases j
    · simpa [returnFit] using h0
    · change (0:ℝ)≠0 ↔ (1:Fin 4)=0 ∨ (1:Fin 4)=3; norm_num <;> decide
    · change (0:ℝ)≠0 ↔ (2:Fin 4)=0 ∨ (2:Fin 4)=3; norm_num <;> decide
    · simpa [returnFit] using hx.2.2.ne'
  · intro lam hl hlt
    by_cases hn : lam≤knotMinus t
    · exact ⟨_,negative_segment B hl hn⟩
    by_cases hp : lam<knotPlus t
    · exact ⟨_,triple123_early B (le_of_lt (lt_of_not_ge hn)) hp.le (hp.trans hside)⟩
    by_cases hc : lam≤knotC t
    · exact ⟨_,positive_segment B hside (le_of_not_gt hp) hc⟩
    have hh := triple124_data B hside (le_of_lt (lt_of_not_ge hc)) hlt.le
    refine ⟨_,hh.1,size013 hh.2.1 ?_ hh.2.2⟩
    rw [exit_b2]
    linarith only [hlt]

#print axioms lastTwo_noReturn
#print axioms lastTwo_return

end
end LastLasso
