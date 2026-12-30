import NT.DynamicalSystems.BasinCrisis.NewtonTopCoefficientVariation
import NT.DynamicalSystems.BasinCrisis.NewtonMeanPivotVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem newtonMean_quotient_comparison {s b N A D : ℝ}
    (hs : 0 < s) (hb : 0 < b) (f g c d : NewtonAnalytic s)
    (hc : b ≤ ‖newtonMean hs c‖) (hd : b ≤ ‖newtonMean hs d‖)
    (hf : ‖(f-g).val‖ ≤ A) (hg : ‖g.val‖ ≤ N) (hcd : ‖(c-d).val‖ ≤ D) :
    ‖newtonMean hs f/newtonMean hs c-newtonMean hs g/newtonMean hs d‖ ≤ A/b+N*D/b^2 := by
  have hid (a : NewtonAnalytic s) : newtonRestrict (le_refl s) a = a := by
    apply Subtype.ext
    ext z
    rfl
  have he := newtonMean_pivot_variation hs (le_refl s) (le_refl s) hb f c g d hc hd
  simp only [hid] at he
  have hdc : ‖(d-c).val‖ ≤ D := by
    change ‖d.val-c.val‖ ≤ D
    rw [norm_sub_rev]
    exact hcd
  exact he.trans (add_le_add (div_le_div_of_nonneg_right hf hb.le)
    (div_le_div_of_nonneg_right (mul_le_mul hg hdc (norm_nonneg _)
      ((norm_nonneg _).trans hg)) (sq_nonneg _)))

private theorem norm_strip_mul_bound {s A B : ℝ} {f g : StripFunction s}
    (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ B) : ‖f*g‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))

/-- Compare the actual first two scalar coefficients produced by the
slow mean. One uses the particular slow datum, the other the free
angle column. The same perturbed denominator is retained in both. -/
theorem reduce_slow_pivot_rotation_variation {s b K D E A X Y : ℝ}
    (hs : 0 < s) (hb : 0 < b)
    (B C : CoupledNewtonData (NewtonAnalytic s)) (x0 xm xv y0 ym yv : NewtonAnalytic s)
    (hB : NewtonColumnsBound B K) (hC : NewtonColumnsBound C K)
    (hD : NewtonColumnsBound (retainedTopDifference B C) D)
    (hE : NewtonResidualsBound C E)
    (hA : NewtonResidualsBound (retainedTopDifference B C) A)
    (hy0 : ‖y0.val‖ ≤ E) (hym : ‖ym.val‖ ≤ K) (hyv : ‖yv.val‖ ≤ K)
    (hX : ‖(x0-y0).val‖ ≤ X) (hYm : ‖(xm-ym).val‖ ≤ Y) (hYv : ‖(xv-yv).val‖ ≤ Y)
    (hpB : b ≤ ‖newtonMean hs (B.slowColumnM xm)‖)
    (hpC : b ≤ ‖newtonMean hs (C.slowColumnM ym)‖) :
    let S := B.reduceSlow (newtonMean hs) x0 xm xv
    let T := C.reduceSlow (newtonMean hs) y0 ym yv
    let L := D+(K*Y+D*K)
    let P := A+(K*X+D*E)
    ‖(B.slowColumnM xm-C.slowColumnM ym).val‖ ≤ L ∧
    ‖S.m0-T.m0‖ ≤ P/b+((1+K)*E)*L/b^2 ∧
    ‖S.mv-T.mv‖ ≤ L/b+((1+K)*K)*L/b^2 := by
  let L := D+(K*Y+D*K)
  let P := A+(K*X+D*E)
  have hD' : ‖B.D.val-C.D.val‖ ≤ D := hD.D
  have hcol {a c : StripFunction s} {x y : NewtonAnalytic s}
      (ha : ‖a-c‖ ≤ D) (hy : ‖y.val‖ ≤ K) (hxy : ‖(x-y).val‖ ≤ Y) :
      ‖a+B.D.val*x.val-(c+C.D.val*y.val)‖ ≤ L := by
    rw [show a+B.D.val*x.val-(c+C.D.val*y.val) =
      (a-c)+(B.D.val*x.val-C.D.val*y.val) by ring]
    exact (norm_add_le _ _).trans (add_le_add ha (strip_product_difference hB.D hy hD' hxy))
  have hm : ‖(B.slowColumnM xm-C.slowColumnM ym).val‖ ≤ L := hcol hD.sm hym hYm
  have hv : ‖(B.slowColumnV xv-C.slowColumnV yv).val‖ ≤ L := hcol hD.sv hyv hYv
  have hpart : ‖(B.slowData x0-C.slowData y0).val‖ ≤ P := by
    change ‖B.slowRhs.val-B.D.val*x0.val-(C.slowRhs.val-C.D.val*y0.val)‖ ≤ _
    rw [show B.slowRhs.val-B.D.val*x0.val-(C.slowRhs.val-C.D.val*y0.val) =
      (B.slowRhs.val-C.slowRhs.val)-(B.D.val*x0.val-C.D.val*y0.val) by ring]
    exact (norm_sub_le _ _).trans (add_le_add hA.slow (strip_product_difference hB.D hy0 hD' hX))
  have hq : ‖(C.slowData y0).val‖ ≤ (1+K)*E :=
    ((norm_sub_le _ _).trans (add_le_add hE.slow (norm_strip_mul_bound hC.D hy0))).trans_eq (by ring)
  have hfree : ‖(C.slowColumnV yv).val‖ ≤ (1+K)*K :=
    ((norm_add_le _ _).trans (add_le_add hC.sv (norm_strip_mul_bound hC.D hyv))).trans_eq (by ring)
  have hnegDiff : ‖(-(B.slowColumnV xv)- -(C.slowColumnV yv)).val‖ ≤ L := by
    change ‖- (B.slowColumnV xv).val- -(C.slowColumnV yv).val‖ ≤ _
    rw [show -(B.slowColumnV xv).val- -(C.slowColumnV yv).val =
      -((B.slowColumnV xv).val-(C.slowColumnV yv).val) by ring,norm_neg]
    exact hv
  have hnegFree : ‖(-(C.slowColumnV yv)).val‖ ≤ (1+K)*K := by
    change ‖-(C.slowColumnV yv).val‖ ≤ _
    rwa [norm_neg]
  refine ⟨hm, newtonMean_quotient_comparison hs hb _ _ _ _ hpB hpC hpart hq hm, ?_⟩
  simpa only [map_neg] using newtonMean_quotient_comparison hs hb _ _ _ _ hpB hpC hnegDiff hnegFree hm

#print axioms newtonMean_quotient_comparison
#print axioms reduce_slow_pivot_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
