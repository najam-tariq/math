import NT.DynamicalSystems.BasinCrisis.PrecriticalStablePlaque

namespace BasinCrisis

open Real Set Function Filter Finset
open scoped Topology BigOperators BasinCrisis

noncomputable section

def coneSlope (D : LiftOperator) (v : CenterVector) : CenterVector :=
  (D (1,v)).1⁻¹ • (D (1,v)).2

theorem norm_log_sub_log_of_lower {a b Λ : ℝ} (hΛ : 0<Λ) (ha : Λ≤a) (hb : Λ≤b) :
    |log a-log b|≤|a-b|/Λ := by
  have h (a b : ℝ) (ha : Λ≤a) (hb : Λ≤b) : log a-log b≤|a-b|/Λ := by
    have ha' := hΛ.trans_le ha
    have hb' := hΛ.trans_le hb
    rw [←log_div ha'.ne' hb'.ne']
    calc
      log (a/b)≤a/b-1 := log_le_sub_one_of_pos (div_pos ha' hb')
      _ = (a-b)/b := by rw [sub_div,div_self hb'.ne']
      _ ≤ |a-b|/b := div_le_div_of_nonneg_right (le_abs_self _) hb'.le
      _ ≤ |a-b|/Λ := div_le_div_of_nonneg_left (abs_nonneg _) hΛ hb
  refine abs_le.mpr ⟨?_,h a b ha hb⟩
  have hh := h b a hb ha
  rw [abs_sub_comm b a] at hh
  linarith only [hh]

set_option maxHeartbeats 1200000 in
theorem paired_cone_step (D E : LiftOperator) (v w : CenterVector)
    {Λ A B : ℝ} (hΛ : 0<Λ) (hRoom : 2*(A+B)≤Λ)
    (hw : ‖w‖≤1) (ha : Λ≤(D (1,v)).1) (hb : Λ≤(E (1,w)).1)
    (hCone : ‖(E (1,w)).2‖≤(E (1,w)).1)
    (hCross : ∀ z : CenterVector, ‖(D (0,z)).1‖≤A*‖z‖)
    (hLower : ∀ z : CenterVector, ‖(D (0,z)).2‖≤B*‖z‖) :
    ‖coneSlope D v-coneSlope E w‖≤(1/2)*‖v-w‖+(2/Λ)*‖D-E‖ ∧
    |log (D (1,v)).1-log (E (1,w)).1|≤(A*‖v-w‖+‖D-E‖)/Λ := by
  let x := D (1,v)
  let y := E (1,w)
  let t := coneSlope E w
  have hx : 0<x.1 := hΛ.trans_le ha
  have hy : 0<y.1 := hΛ.trans_le hb
  have ht : ‖t‖≤1 := by
    change ‖y.1⁻¹ • y.2‖≤1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),←div_eq_inv_mul]
    exact (div_le_iff₀ hy).mpr (by simpa only [one_mul] using hCone)
  have hId : x-y = D (0,v-w)+(D-E) (1,w) := by
    change D (1,v)-E (1,w)=D (0,v-w)+(D (1,w)-E (1,w))
    have hV : (0,v-w)=((1:ℝ),v)-(1,w) := by simp
    rw [hV,D.map_sub]
    abel
  have hErr : ‖(D-E) (1,w)‖≤‖D-E‖ := by
    have h := (D-E).le_opNorm (1,w)
    have hh : ‖((1:ℝ),w)‖=1 := by rw [Prod.norm_mk,norm_one,max_eq_left hw]
    rwa [hh,mul_one] at h
  have hF : ‖x.1-y.1‖≤A*‖v-w‖+‖D-E‖ := by
    change ‖(x-y).1‖≤_
    rw [hId]
    exact (norm_add_le _ _).trans
      (add_le_add (hCross _) ((norm_fst_le _).trans hErr))
  have hZ : ‖x.2-y.2‖≤B*‖v-w‖+‖D-E‖ := by
    change ‖(x-y).2‖≤_
    rw [hId]
    exact (norm_add_le _ _).trans
      (add_le_add (hLower _) ((norm_snd_le _).trans hErr))
  have hRel : x.1 • (coneSlope D v-t)=(x.2-y.2)+(y.1-x.1) • t := by
    have htY : y.1 • t=y.2 := by
      change y.1 • (y.1⁻¹ • y.2)=y.2
      rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
    change x.1 • (x.1⁻¹ • x.2-t)=(x.2-y.2)+(y.1-x.1) • t
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hx.ne',one_smul,sub_smul,htY]
    abel
  have hScale : Λ*‖coneSlope D v-t‖≤(Λ/2)*‖v-w‖+2*‖D-E‖ := by
    calc
      Λ*‖coneSlope D v-t‖ ≤ x.1*‖coneSlope D v-t‖ :=
        mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖x.1 • (coneSlope D v-t)‖ := by rw [norm_smul,Real.norm_of_nonneg hx.le]
      _ ≤ ‖x.2-y.2‖+‖y.1-x.1‖*‖t‖ := by rw [hRel]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ ≤ ‖x.2-y.2‖+(A*‖v-w‖+‖D-E‖) := by
        have h := mul_le_mul_of_nonneg_left ht (norm_nonneg (y.1-x.1))
        rw [mul_one] at h
        exact add_le_add le_rfl (h.trans (by simpa only [norm_sub_rev] using hF))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show A+B≤Λ/2 by linarith only [hRoom]) (norm_nonneg (v-w))
        linarith only [h,hZ]
  constructor
  · have hh : ‖coneSlope D v-coneSlope E w‖≤((Λ/2)*‖v-w‖+2*‖D-E‖)/Λ :=
      (le_div_iff₀ hΛ).mpr (by rw [mul_comm]; exact hScale)
    convert hh using 1
    field_simp [hΛ.ne']
  · refine (norm_log_sub_log_of_lower hΛ ha hb).trans ?_
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hF) hΛ.le

set_option maxHeartbeats 1000000 in
/-- For two propagated cone directions, a bounded sum of changes
in the actual derivative gives a uniform comparison of all finite
horizontal Jacobian products. The starting directions may differ. -/
theorem paired_horizontal_log_product_at
    (D E : ℕ→LiftOperator) (v w : ℕ→CenterVector)
    {Λ A B C : ℝ} (hΛ : 0<Λ) (hA : 0≤A) (hRoom : 2*(A+B)≤Λ)
    (hv : ∀ j, ‖v j‖≤1) (hw : ∀ j, ‖w j‖≤1)
    (ha : ∀ j, Λ≤(D j (1,v j)).1) (hb : ∀ j, Λ≤(E j (1,w j)).1)
    (hCone : ∀ j, ‖(E j (1,w j)).2‖≤(E j (1,w j)).1)
    (hCross : ∀ j z, ‖(D j (0,z)).1‖≤A*‖z‖)
    (hLower : ∀ j z, ‖(D j (0,z)).2‖≤B*‖z‖)
    (hStepD : ∀ j, v (j+1)=coneSlope (D j) (v j))
    (hStepE : ∀ j, w (j+1)=coneSlope (E j) (w j))
    (n : ℕ) (hSum : (∑ j ∈ range n, ‖D j-E j‖)≤C) :
     |log (∏ j ∈ range n, (D j (1,v j)).1)-log (∏ j ∈ range n, (E j (1,w j)).1)|
      ≤(A*(4+(4/Λ)*C)+C)/Λ := by
  let s j := ‖v j-w j‖
  let d j := ‖D j-E j‖
  have hPair (j : ℕ) := paired_cone_step (D j) (E j) (v j) (w j) hΛ hRoom
    (hw j) (ha j) (hb j) (hCone j) (hCross j) (hLower j)
  have hS (j : ℕ) : s (j+1)≤(1/2)*s j+(2/Λ)*d j := by
    dsimp [s,d]
    rw [hStepD,hStepE]
    exact (hPair j).1
  have hTel (n : ℕ) : (1/2)*(∑ j ∈ range n, s j) + s n ≤ s 0 + (2/Λ)*(∑ j ∈ range n, d j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      linarith only [ih,hS n]
  have hS₀ : s 0≤2 := (norm_sub_le _ _).trans (by linarith only [hv 0,hw 0])
  have hSumS : (∑ j ∈ range n, s j)≤4+(4/Λ)*C := by
    have h := mul_le_mul_of_nonneg_left hSum (div_nonneg (by norm_num : (0:ℝ)≤2) hΛ.le)
    change (2/Λ)*(∑ j ∈ range n, d j)≤(2/Λ)*C at h
    rw [show (4:ℝ)/Λ=2*(2/Λ) by ring]
    have hSN : 0 ≤ s n := norm_nonneg _
    linarith only [h,hTel n,hS₀,hSN]
  rw [Real.log_prod (fun j _ => (hΛ.trans_le (ha j)).ne'),
    Real.log_prod (fun j _ => (hΛ.trans_le (hb j)).ne'),←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, |log (D j (1,v j)).1-log (E j (1,w j)).1| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (A*s j+d j)/Λ := sum_le_sum fun j _ => (hPair j).2
    _ = (A*(∑ j ∈ range n, s j)+(∑ j ∈ range n, d j))/Λ := by
      simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hSumS hA) hSum) hΛ.le

theorem paired_horizontal_log_product
    (D E : ℕ→LiftOperator) (v w : ℕ→CenterVector)
    {Λ A B C : ℝ} (hΛ : 0<Λ) (hA : 0≤A) (hRoom : 2*(A+B)≤Λ)
    (hv : ∀ j, ‖v j‖≤1) (hw : ∀ j, ‖w j‖≤1)
    (ha : ∀ j, Λ≤(D j (1,v j)).1) (hb : ∀ j, Λ≤(E j (1,w j)).1)
    (hCone : ∀ j, ‖(E j (1,w j)).2‖≤(E j (1,w j)).1)
    (hCross : ∀ j z, ‖(D j (0,z)).1‖≤A*‖z‖)
    (hLower : ∀ j z, ‖(D j (0,z)).2‖≤B*‖z‖)
    (hStepD : ∀ j, v (j+1)=coneSlope (D j) (v j))
    (hStepE : ∀ j, w (j+1)=coneSlope (E j) (w j))
    (hSum : ∀ n, (∑ j ∈ range n, ‖D j-E j‖)≤C) :
    ∀ n : ℕ, |log (∏ j ∈ range n, (D j (1,v j)).1)-log (∏ j ∈ range n, (E j (1,w j)).1)|
      ≤(A*(4+(4/Λ)*C)+C)/Λ := fun n =>
  paired_horizontal_log_product_at D E v w hΛ hA hRoom hv hw ha hb hCone hCross hLower
    hStepD hStepE n (hSum n)

#print axioms norm_log_sub_log_of_lower
#print axioms paired_cone_step
#print axioms paired_horizontal_log_product_at
#print axioms paired_horizontal_log_product

end
end BasinCrisis
