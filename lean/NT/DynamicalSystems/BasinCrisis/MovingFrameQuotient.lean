import Mathlib

namespace BasinCrisis

noncomputable section

variable {A : Type*} [NormedCommRing A]

/-- Linear response of a numerator read through a moving inverse phase
coordinate. This formulation also works in the algebra of bounded
strip functions, where only the specified inverses are used. -/
def frameRatioVariation (k a da dt : A) : A := k * (da - (k*a)*dt)

theorem frameRatioExact {t t' k k' a a' : A} (hk : k*t=1) (hk' : k'*t'=1) :
    k'*a' - k*a = k' * ((a'-a) - (k*a)*(t'-t)) ∧
    k'*a' - k*a - frameRatioVariation k a (a'-a) (t'-t) =
      -k * (t'-t) * (k'*a' - k*a) := by
  have h₁ : k'*a' - k*a = k' * ((a'-a) - (k*a)*(t'-t)) := by
    linear_combination (k*a)*hk' - (k'*a)*hk
  refine ⟨h₁, ?_⟩
  unfold frameRatioVariation
  rw [h₁]
  have hi : k'-k = -k*(t'-t)*k' := by
    linear_combination k * hk' - k' * hk
  calc
    _ = (k'-k)*((a'-a)-(k*a)*(t'-t)) := by ring
    _ = _ := by rw [hi]; ring

private theorem norm_mul_frame_le {x y : A} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem frameRatioVariation_bound {k a da dt : A} {d : ℝ}
    (hk : ‖k‖ ≤ 2) (ha : ‖a‖ ≤ 1) (hda : ‖da‖ ≤ d) (hdt : ‖dt‖ ≤ d) :
    ‖frameRatioVariation k a da dt‖ ≤ 6*d := by
  have hratio : ‖k*a‖ ≤ 2 := (norm_mul_frame_le hk ha).trans_eq (by norm_num)
  have hnum := (norm_sub_le da ((k*a)*dt)).trans (add_le_add hda (norm_mul_frame_le hratio hdt))
  exact (norm_mul_frame_le hk hnum).trans_eq (by ring)

theorem frameRatioBounds {t t' k k' a a' : A} {d : ℝ} (hk : k*t=1) (hk' : k'*t'=1)
    (hk₀ : ‖k‖ ≤ 2) (hk₀' : ‖k'‖ ≤ 2) (ha : ‖a‖ ≤ 1)
    (hda : ‖a'-a‖ ≤ d) (hdt : ‖t'-t‖ ≤ d) :
    ‖k'*a' - k*a‖ ≤ 6*d ∧
      ‖k'*a' - k*a - frameRatioVariation k a (a'-a) (t'-t)‖ ≤ 12*d^2 := by
  obtain ⟨h₁,h₂⟩ := frameRatioExact (a := a) (a' := a') hk hk'
  have hratio : ‖k*a‖ ≤ 2 := (norm_mul_frame_le hk₀ ha).trans_eq (by norm_num)
  have hnum := (norm_sub_le (a'-a) ((k*a)*(t'-t))).trans
    (add_le_add hda (norm_mul_frame_le hratio hdt))
  have hdiff : ‖k'*a' - k*a‖ ≤ 6*d := by
    rw [h₁]
    exact (norm_mul_frame_le hk₀' hnum).trans_eq (by ring)
  refine ⟨hdiff, ?_⟩
  rw [h₂]
  exact (norm_mul_frame_le (norm_mul_frame_le (by simpa only [norm_neg] using hk₀ : ‖-k‖ ≤ 2) hdt) hdiff).trans_eq (by ring)

/-- One normal entry read from an ambient column in the tangent
frame. Here `a` is a normal tangent coordinate, `p` is the phase
entry of the ambient column, and `u` is its normal entry. -/
def movingNormalEntry (k a p u : A) : A := u - (k*a)*p

def movingNormalEntryVariation (k a p dt da dp du : A) : A :=
  du - (k*a)*dp - frameRatioVariation k a da dt * p

theorem movingNormalEntryVariation_sub
    (k a p dt da dp du et ea ep eu : A) :
    movingNormalEntryVariation k a p dt da dp du -
      movingNormalEntryVariation k a p et ea ep eu =
    movingNormalEntryVariation k a p (dt-et) (da-ea) (dp-ep) (du-eu) := by
  unfold movingNormalEntryVariation frameRatioVariation
  ring

theorem movingNormalEntryVariation_bound {k a p dt da dp du : A} {d B : ℝ}
    (hk : ‖k‖ ≤ 2) (ha : ‖a‖ ≤ 1) (hp : ‖p‖ ≤ B)
    (hdt : ‖dt‖ ≤ d) (hda : ‖da‖ ≤ d) (hdp : ‖dp‖ ≤ d) (hdu : ‖du‖ ≤ d) :
    ‖movingNormalEntryVariation k a p dt da dp du‖ ≤ (3+6*B)*d := by
  have hratio : ‖k*a‖ ≤ 2 := (norm_mul_frame_le hk ha).trans_eq (by norm_num)
  have hv := frameRatioVariation_bound hk ha hda hdt
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hdu (norm_mul_frame_le hratio hdp))) (norm_mul_frame_le hv hp)).trans_eq (by ring))

/-- The true entry change and its quadratic remainder, retaining the
phase entry of the ambient column and the moving tangent. -/
theorem movingNormalEntry_bounds {t t' k k' a a' p p' u u' : A} {d B : ℝ}
    (hk : k*t=1) (hk' : k'*t'=1) (hk₀ : ‖k‖ ≤ 2) (hk₀' : ‖k'‖ ≤ 2)
    (ha : ‖a‖ ≤ 1) (hp : ‖p‖ ≤ B) (hp' : ‖p'‖ ≤ B)
    (hdt : ‖t'-t‖ ≤ d) (hda : ‖a'-a‖ ≤ d) (hdp : ‖p'-p‖ ≤ d) (hdu : ‖u'-u‖ ≤ d) :
    ‖movingNormalEntry k' a' p' u' - movingNormalEntry k a p u‖ ≤ (3+6*B)*d ∧
    ‖movingNormalEntry k' a' p' u' - movingNormalEntry k a p u -
      movingNormalEntryVariation k a p (t'-t) (a'-a) (p'-p) (u'-u)‖ ≤ (6+12*B)*d^2 := by
  let r := k*a
  let r' := k'*a'
  let v := frameRatioVariation k a (a'-a) (t'-t)
  have hr : ‖r‖ ≤ 2 := (norm_mul_frame_le hk₀ ha).trans_eq (by norm_num)
  obtain ⟨hδ, hR⟩ := frameRatioBounds hk hk' hk₀ hk₀' ha hda hdt
  have hchange : movingNormalEntry k' a' p' u' - movingNormalEntry k a p u =
      (u'-u) - r*(p'-p) - (r'-r)*p' := by
    dsimp only [movingNormalEntry, r, r']
    ring
  have hrest : movingNormalEntry k' a' p' u' - movingNormalEntry k a p u -
      movingNormalEntryVariation k a p (t'-t) (a'-a) (p'-p) (u'-u) =
    -((r'-r-v)*p) - (r'-r)*(p'-p) := by
    dsimp only [movingNormalEntry, movingNormalEntryVariation, r, r', v]
    ring
  constructor
  · rw [hchange]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add hdu (norm_mul_frame_le hr hdp))) (norm_mul_frame_le hδ hp')).trans_eq (by ring))
  · rw [hrest]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add (norm_mul_frame_le hR hp) (norm_mul_frame_le hδ hdp)).trans_eq (by ring)

#print axioms frameRatioExact
#print axioms frameRatioBounds
#print axioms movingNormalEntryVariation_bound
#print axioms movingNormalEntry_bounds

end
end BasinCrisis
