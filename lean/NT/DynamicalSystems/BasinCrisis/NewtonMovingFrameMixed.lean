import NT.DynamicalSystems.BasinCrisis.NewtonNormalPredictionVariation
import NT.DynamicalSystems.BasinCrisis.NewtonUniformScale

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The entry error from the exact ambient increment is the product
of two first-order changes. The inverse phase coordinates are the
actual reciprocals at the old and new sampled tangent. -/
theorem moving_normal_remainder_factor {A : Type*} [NormedCommRing A]
    {k l t T a b p q u v : A} (hk : k*t=1) (hl : l*T=1) :
    movingNormalEntry l b q v-movingNormalEntry k a p u-
      movingNormalEntryVariation k a p (T-t) (b-a) (q-p) (v-u) =
      (l*((b-a)-(k*a)*(T-t)))*((k*p)*(T-t)-(q-p)) := by
  obtain ⟨hd,hr⟩ := frameRatioExact (a:=a) (a':=b) hk hl
  calc
    _ = -((l*b-k*a-frameRatioVariation k a (b-a) (T-t))*p)-(l*b-k*a)*(q-p) := by
      unfold movingNormalEntry movingNormalEntryVariation
      ring
    _ = _ := by rw [hr,hd]; ring

private theorem moving_strip_mul_le {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

set_option maxHeartbeats 850000 in
/-- The entrywise mixed estimate retains two factors of the increment
size on a moving-frame difference and one on an increment difference. -/
theorem moving_normal_factor_mixed_bound {s K F d E : ℝ}
    {k l a p k' l' a' p' dt da dp dt' da' dp' : StripFunction s}
    (hk : ‖k‖ ≤ K) (hl : ‖l‖ ≤ K) (ha : ‖a‖ ≤ K) (hp : ‖p‖ ≤ K)
    (hk' : ‖k'‖ ≤ K) (hl' : ‖l'‖ ≤ K) (ha' : ‖a'‖ ≤ K) (hp' : ‖p'‖ ≤ K)
    (hdk : ‖k-k'‖ ≤ F) (hdl : ‖l-l'‖ ≤ F) (hda : ‖a-a'‖ ≤ F) (hdp : ‖p-p'‖ ≤ F)
    (ht : ‖dt‖ ≤ d) (hA : ‖da‖ ≤ d) (hP : ‖dp‖ ≤ d)
    (ht' : ‖dt'‖ ≤ d) (hA' : ‖da'‖ ≤ d) (hP' : ‖dp'‖ ≤ d)
    (hEt : ‖dt-dt'‖ ≤ E) (hEa : ‖da-da'‖ ≤ E) (hEp : ‖dp-dp'‖ ≤ E) :
    ‖(l*(da-(k*a)*dt))*((k*p)*dt-dp)-(l'*(da'-(k'*a')*dt'))*((k'*p')*dt'-dp')‖ ≤
      2*K*(1+K^2)^2*d*E+(1+K^2)*(1+5*K^2)*F*d^2 := by
  let B := 1+K^2
  let X := da-(k*a)*dt
  let X' := da'-(k'*a')*dt'
  let Y := (k*p)*dt-dp
  let Y' := (k'*p')*dt'-dp'
  have hmul {a b : StripFunction s} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) : ‖a*b‖ ≤ K^2 :=
    (moving_strip_mul_le ha hb).trans_eq (by ring)
  have hmul' {a b c e : StripFunction s} (ha : ‖a‖ ≤ K) (he : ‖e‖ ≤ K)
      (hac : ‖a-c‖ ≤ F) (hbe : ‖b-e‖ ≤ F) : ‖a*b-c*e‖ ≤ 2*K*F :=
    (strip_product_difference ha he hac hbe).trans_eq (by ring)
  have hX : ‖X‖ ≤ B*d := ((norm_sub_le _ _).trans
    (add_le_add hA (moving_strip_mul_le (hmul hk ha) ht))).trans_eq (by unfold B; ring)
  have hX' : ‖X'‖ ≤ B*d := ((norm_sub_le _ _).trans
    (add_le_add hA' (moving_strip_mul_le (hmul hk' ha') ht'))).trans_eq (by unfold B; ring)
  have hY' : ‖Y'‖ ≤ B*d := ((norm_sub_le _ _).trans
    (add_le_add (moving_strip_mul_le (hmul hk' hp') ht') hP')).trans_eq (by unfold B; ring)
  have hDX : ‖X-X'‖ ≤ B*E+2*K*F*d := by
    rw [show X-X' = (da-da')-((k*a)*dt-(k'*a')*dt') by unfold X X'; ring]
    exact ((norm_sub_le _ _).trans (add_le_add hEa
      (strip_product_difference (hmul hk ha) ht' (hmul' hk ha' hdk hda) hEt))).trans_eq (by unfold B; ring)
  have hDY : ‖Y-Y'‖ ≤ B*E+2*K*F*d := by
    rw [show Y-Y' = ((k*p)*dt-(k'*p')*dt')-(dp-dp') by unfold Y Y'; ring]
    exact ((norm_sub_le _ _).trans (add_le_add
      (strip_product_difference (hmul hk hp) ht' (hmul' hk hp' hdk hdp) hEt) hEp)).trans_eq (by unfold B; ring)
  exact ((strip_product_difference (moving_strip_mul_le hl hX) hY'
    (strip_product_difference hl hX' hdl hDX) hDY)).trans_eq (by unfold B; ring)

/-- The exact Taylor remainder of the normal read, before any
approximation of the ambient tangent or derivative columns. -/
def framedNormalExactRemainder {A : Type*} [NormedCommRing A] (k l : A)
    (X Y : MovingFrameColumns A) : NormalBlock A :=
  ((framedNormalBlock l Y).delta (framedNormalBlock k X)).delta
      (framedNormalVariation k X (Y.delta X))

set_option maxHeartbeats 950000 in
theorem framed_normal_exact_remainder_mixed {s K F d E : ℝ}
    {k l k' l' : StripFunction s} {X Y X' Y' : MovingFrameColumns (StripFunction s)}
    (hi : k*X.tangent.1=1) (hj : l*Y.tangent.1=1)
    (hi' : k'*X'.tangent.1=1) (hj' : l'*Y'.tangent.1=1)
    (hk : ‖k‖ ≤ K) (hl : ‖l‖ ≤ K) (hk' : ‖k'‖ ≤ K) (hl' : ‖l'‖ ≤ K)
    (hX : MovingFrameBound X K) (hX' : MovingFrameBound X' K)
    (hdk : ‖k-k'‖ ≤ F) (hdl : ‖l-l'‖ ≤ F) (hF : MovingFrameBound (X.delta X') F)
    (hd : MovingFrameBound (Y.delta X) d) (hd' : MovingFrameBound (Y'.delta X') d)
    (hE : MovingFrameBound ((Y.delta X).delta (Y'.delta X')) E) :
    NormalBlockBound ((framedNormalExactRemainder k l X Y).delta (framedNormalExactRemainder k' l' X' Y'))
      (2*K*(1+K^2)^2*d*E+(1+K^2)*(1+5*K^2)*F*d^2) := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [framedNormalExactRemainder,NormalBlock.delta,framedNormalBlock,framedNormalVariation,
      MovingFrameColumns.delta,Prod.fst_sub,Prod.snd_sub]
    rw [moving_normal_remainder_factor hi hj,moving_normal_remainder_factor hi' hj']
    exact moving_normal_factor_mixed_bound hk hl hX.tangent.2.1 hX.fast.1 hk' hl' hX'.tangent.2.1 hX'.fast.1
      hdk hdl hF.tangent.2.1 hF.fast.1 hd.tangent.1 hd.tangent.2.1 hd.fast.1
      hd'.tangent.1 hd'.tangent.2.1 hd'.fast.1 hE.tangent.1 hE.tangent.2.1 hE.fast.1
  · dsimp only [framedNormalExactRemainder,NormalBlock.delta,framedNormalBlock,framedNormalVariation,
      MovingFrameColumns.delta,Prod.fst_sub,Prod.snd_sub]
    rw [moving_normal_remainder_factor hi hj,moving_normal_remainder_factor hi' hj']
    exact moving_normal_factor_mixed_bound hk hl hX.tangent.2.1 hX.slow.1 hk' hl' hX'.tangent.2.1 hX'.slow.1
      hdk hdl hF.tangent.2.1 hF.slow.1 hd.tangent.1 hd.tangent.2.1 hd.slow.1
      hd'.tangent.1 hd'.tangent.2.1 hd'.slow.1 hE.tangent.1 hE.tangent.2.1 hE.slow.1
  · dsimp only [framedNormalExactRemainder,NormalBlock.delta,framedNormalBlock,framedNormalVariation,
      MovingFrameColumns.delta,Prod.fst_sub,Prod.snd_sub]
    rw [moving_normal_remainder_factor hi hj,moving_normal_remainder_factor hi' hj']
    exact moving_normal_factor_mixed_bound hk hl hX.tangent.2.2 hX.fast.1 hk' hl' hX'.tangent.2.2 hX'.fast.1
      hdk hdl hF.tangent.2.2 hF.fast.1 hd.tangent.1 hd.tangent.2.2 hd.fast.1
      hd'.tangent.1 hd'.tangent.2.2 hd'.fast.1 hE.tangent.1 hE.tangent.2.2 hE.fast.1
  · dsimp only [framedNormalExactRemainder,NormalBlock.delta,framedNormalBlock,framedNormalVariation,
      MovingFrameColumns.delta,Prod.fst_sub,Prod.snd_sub]
    rw [moving_normal_remainder_factor hi hj,moving_normal_remainder_factor hi' hj']
    exact moving_normal_factor_mixed_bound hk hl hX.tangent.2.2 hX.slow.1 hk' hl' hX'.tangent.2.2 hX'.slow.1
      hdk hdl hF.tangent.2.2 hF.slow.1 hd.tangent.1 hd.tangent.2.2 hd.slow.1
      hd'.tangent.1 hd'.tangent.2.2 hd'.slow.1 hE.tangent.1 hE.tangent.2.2 hE.slow.1

#print axioms moving_normal_remainder_factor
#print axioms framed_normal_exact_remainder_mixed

end
end CoupledNewtonData
end BasinCrisis
