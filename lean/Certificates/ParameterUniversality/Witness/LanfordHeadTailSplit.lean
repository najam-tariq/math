import Witness.LanfordResidualCertificate

namespace FeigenbaumTangency
open Set Function
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def expandingSlopeTransform (a : ℝ) (b : E →L[ℝ] ℝ) (c : E) (D : E →L[ℝ] E)
    (l : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  (a+l c)⁻¹ • (b+l.comp D)

omit [CompleteSpace E] in
theorem exists_left_expanding_slope {a : ℝ} {b : E →L[ℝ] ℝ} {c : E} {D : E →L[ℝ] E}
    (ha : 4≤a) (hb : ‖b‖≤(11:ℝ)/10) (hc : ‖c‖≤(7:ℝ)/10)
    (hD : ‖D‖≤(7:ℝ)/10) :
    ∃ (l : E →L[ℝ] ℝ) (lam : ℝ), ‖l‖≤(2:ℝ)/5 ∧ (7:ℝ)/2≤lam ∧
      lam=a+l c ∧ ∀ y, b y+l (D y)=lam*l y := by
  let C := Metric.closedBall (0 : E →L[ℝ] ℝ) ((2:ℝ)/5)
  let F := expandingSlopeTransform a b c D
  have ha₀ (l : E →L[ℝ] ℝ) (hl : l∈C) : (7:ℝ)/2≤a+l c := by
    have hln : ‖l‖≤(2:ℝ)/5 := by simpa [C,Metric.mem_closedBall,dist_eq_norm] using hl
    have hlc := (l.le_opNorm c).trans
      (mul_le_mul hln hc (norm_nonneg c) (by norm_num))
    rw [Real.norm_eq_abs] at hlc
    have h := (abs_le.mp hlc).1
    linarith only [ha,h]
  have hN (l : E →L[ℝ] ℝ) (hl : l∈C) : ‖b+l.comp D‖≤(7:ℝ)/5 := by
    have hln : ‖l‖≤(2:ℝ)/5 := by simpa [C,Metric.mem_closedBall,dist_eq_norm] using hl
    have h := (ContinuousLinearMap.opNorm_comp_le l D).trans
      (mul_le_mul hln hD (norm_nonneg D) (by norm_num))
    have h' := norm_add_le b (l.comp D)
    linarith only [h,h',hb]
  have hInv (l : E →L[ℝ] ℝ) (hl : l∈C) : |(a+l c)⁻¹|≤(2:ℝ)/7 := by
    rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (ha₀ l hl)))]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<7/2) (ha₀ l hl)).trans (by norm_num)
  have hmaps : MapsTo F C C := by
    intro l hl
    rw [show F l=expandingSlopeTransform a b c D l from rfl]
    change dist (expandingSlopeTransform a b c D l) 0≤(2:ℝ)/5
    rw [dist_zero_right, expandingSlopeTransform,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hInv l hl) (hN l hl) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hLip : LipschitzOnWith ((1:ℝ≥0)/3) F C := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro l hl m hm
    rw [dist_eq_norm,dist_eq_norm]
    let x := a+l c
    let y := a+m c
    have hx : (7:ℝ)/2≤x := ha₀ l hl
    have hy : (7:ℝ)/2≤y := ha₀ m hm
    have hxp : 0<x := lt_of_lt_of_le (by norm_num) hx
    have hyp : 0<y := lt_of_lt_of_le (by norm_num) hy
    have hXY : |x-y|≤((7:ℝ)/10)*‖l-m‖ := by
      have h : x-y=(l-m) c := by change a+l c-(a+m c)=l c-m c; ring
      rw [h,←Real.norm_eq_abs]
      exact (((l-m).le_opNorm c).trans
        (mul_le_mul_of_nonneg_left hc (norm_nonneg _))).trans (by rw [mul_comm])
    have hI : |x⁻¹-y⁻¹|≤((2:ℝ)/35)*‖l-m‖ := by
      have h : x⁻¹-y⁻¹=(y-x)/(x*y) := by field_simp
      rw [h,abs_div,abs_of_pos (mul_pos hxp hyp),abs_sub_comm,div_le_iff₀ (mul_pos hxp hyp)]
      have hxy : (49:ℝ)/4≤x*y := by nlinarith only [mul_le_mul hx hy (by norm_num) hxp.le]
      calc
        |x-y| ≤ ((7:ℝ)/10)*‖l-m‖ := hXY
        _ = ((2:ℝ)/35)*‖l-m‖*(49/4) := by ring
        _ ≤ ((2:ℝ)/35)*‖l-m‖*(x*y) := mul_le_mul_of_nonneg_left hxy (by positivity)
    let n : E →L[ℝ] ℝ := (l-m).comp D
    have hn : ‖n‖≤((7:ℝ)/10)*‖l-m‖ :=
      ((ContinuousLinearMap.opNorm_comp_le (l-m) D).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))).trans (by rw [mul_comm])
    have he : F l-F m=(x⁻¹-y⁻¹) • (b+l.comp D)+y⁻¹ • n := by
      ext z
      change x⁻¹*(b z+l (D z))-y⁻¹*(b z+m (D z))=
        (x⁻¹-y⁻¹)*(b z+l (D z))+y⁻¹*(l (D z)-m (D z))
      ring
    rw [he]
    have h₁ : ‖(x⁻¹-y⁻¹) • (b+l.comp D)‖≤((2:ℝ)/35)*‖l-m‖*(7/5) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hI (hN l hl) (norm_nonneg _) (by positivity)
    have h₂ : ‖y⁻¹ • n‖≤((2:ℝ)/7)*(((7:ℝ)/10)*‖l-m‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hInv m hm) hn (norm_nonneg _) (by norm_num)
    have h := norm_add_le ((x⁻¹-y⁻¹) • (b+l.comp D)) (y⁻¹ • n)
    norm_num at *
    linarith only [h,h₁,h₂,norm_nonneg (l-m)]
  have hctr : ContractingWith ((1:ℝ≥0)/3) (hmaps.restrict F C C) := by
    refine ⟨by norm_num,?_⟩
    exact hLip.mapsToRestrict hmaps
  letI : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty C := ⟨⟨0,Metric.mem_closedBall_self (by norm_num)⟩⟩
  let w := ContractingWith.fixedPoint _ hctr
  have hw := hctr.fixedPoint_isFixedPt
  have hw' : F (w:E →L[ℝ] ℝ)=w := congrArg Subtype.val hw
  let l : E →L[ℝ] ℝ := w
  have hwBound : dist l 0≤(2:ℝ)/5 := Metric.mem_closedBall.mp w.2
  rw [dist_zero_right] at hwBound
  refine ⟨l,a+l c,hwBound,ha₀ l w.2,rfl,?_⟩
  intro z
  have hz := congrArg (fun f : E →L[ℝ] ℝ => f z) hw'
  change (a+l c)⁻¹*(b z+l (D z))=l z at hz
  have hne : a+l c≠0 := by linarith only [ha₀ l w.2]
  exact (inv_mul_eq_iff_eq_mul₀ hne).mp hz

/-- The four block bounds give an exact expanding left and right
direction and strict contraction on the invariant kernel in the
tail norm. No invertibility on the stable part is required. -/
theorem exists_headTail_hyperbolic_split
    {a : ℝ} {b : E →L[ℝ] ℝ} {c : E} {D : E →L[ℝ] E}
    (ha : 4≤a) (hb : ‖b‖≤(11:ℝ)/10) (hc : ‖c‖≤(7:ℝ)/10) (hD : ‖D‖≤(7:ℝ)/10) :
    ∃ (l : E →L[ℝ] ℝ) (lam : ℝ) (u : E),
      ‖l‖≤(2:ℝ)/5 ∧ (7:ℝ)/2≤lam ∧
      (∀ x y, a*x+b y+l (x • c+D y)=lam*(x+l y)) ∧
      a+b u=lam ∧ c+D u=lam • u ∧ (9:ℝ)/10≤1+l u ∧
      ∀ x y, x+l y=0 → ‖x • c+D y‖≤((49:ℝ)/50)*‖y‖ := by
  obtain ⟨l,lam,hl,hlam,hlam_eq,hleft⟩ := exists_left_expanding_slope ha hb hc hD
  have hlam_pos : 0<lam := by linarith only [hlam]
  have h1 : |lam⁻¹|≤(2:ℝ)/7 := by
    rw [abs_of_pos (inv_pos.mpr hlam_pos)]
    exact (inv_anti₀ (by norm_num : (0:ℝ)<7/2) hlam).trans (by norm_num)
  let G := fun y : E => lam⁻¹ • (c+D y)
  have hG : ContractingWith ((1:ℝ≥0)/5) G := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    have h : G x-G y=lam⁻¹ • D (x-y) := by
      simp only [G,←smul_sub,←map_sub,add_sub_add_left_eq_sub]
    rw [h,norm_smul,Real.norm_eq_abs]
    have hD' := (D.le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have B := mul_le_mul h1 hD' (norm_nonneg _) (by norm_num)
    change |lam⁻¹| * ‖D (x-y)‖ ≤ ((1:ℝ)/5)*‖x-y‖
    exact B.trans_eq (by ring)
  let u := ContractingWith.fixedPoint G hG
  have hu : G u=u := hG.fixedPoint_isFixedPt
  have hu_eq : c+D u=lam • u := by
    calc
      c+D u=lam • G u := by
        change c+D u=lam • (lam⁻¹ • (c+D u))
        rw [smul_smul,mul_inv_cancel₀ hlam_pos.ne',one_smul]
      _ = lam • u := by rw [hu]
  have huB : ‖u‖≤(1:ℝ)/4 := by
    have h := norm_add_le c (D u)
    have hD' := (D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
    rw [hu_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hlam_pos] at h
    have hLam := mul_le_mul_of_nonneg_right hlam (norm_nonneg u)
    linarith only [h,hc,hD',hLam]
  have hlu := (l.le_opNorm u).trans (mul_le_mul hl huB (norm_nonneg u) (by norm_num))
  rw [Real.norm_eq_abs] at hlu
  have hleft' (x : ℝ) (y : E) : a*x+b y+l (x • c+D y)=lam*(x+l y) := by
    rw [map_add,map_smul,smul_eq_mul,←add_assoc,add_right_comm _ (b y) _,add_assoc,hleft,hlam_eq]
    ring
  refine ⟨l,lam,u,hl,hlam,hleft',?_,hu_eq,by linarith only [(abs_le.mp hlu).1],?_⟩
  · have h := hleft' 1 u
    rw [one_smul,hu_eq,map_smul,smul_eq_mul] at h
    linarith only [h]
  · intro x y hxy
    have he : x=-(l y) := eq_neg_of_add_eq_zero_left hxy
    have hDx := (D.le_opNorm y).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg y))
    have hxB : |x|≤((2:ℝ)/5)*‖y‖ := by
      rw [he,abs_neg,←Real.norm_eq_abs]
      exact (l.le_opNorm y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    have hC := mul_le_mul hxB hc (norm_nonneg c) (by positivity : 0≤(2:ℝ)/5*‖y‖)
    have h := norm_add_le (x • c) (D y)
    rw [norm_smul,Real.norm_eq_abs] at h
    linarith only [h,hC,hDx]

#print axioms exists_headTail_hyperbolic_split

#print axioms exists_left_expanding_slope
end
end FeigenbaumTangency
