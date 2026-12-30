import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace FeigenbaumTangency
open Set Function
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A derivative together with a local quadratic error bound in norm. -/
def LocalQuadraticModel (f : E→F) (p : E) : Prop :=
  ∃ A : E→L[ℝ] F, HasFDerivAt f A p ∧
    ∃ r>0, ∃ M≥0, ∀ x, ‖x-p‖≤r → ‖f x-f p-A (x-p)‖≤M*‖x-p‖^2

theorem LocalQuadraticModel.of_clm (A : E→L[ℝ] F) (p : E) :
    LocalQuadraticModel A p := by
  refine ⟨A,A.hasFDerivAt,1,zero_lt_one,0,le_rfl,fun x _ => ?_⟩
  rw [map_sub,sub_self,norm_zero,zero_mul]

theorem LocalQuadraticModel.const (c : F) (p : E) :
    LocalQuadraticModel (fun _ => c) p := by
  refine ⟨0,hasFDerivAt_const _ _,1,zero_lt_one,0,le_rfl,fun x _ => ?_⟩
  simp

theorem LocalQuadraticModel.add {f g : E→F} {p : E}
    (hf : LocalQuadraticModel f p) (hg : LocalQuadraticModel g p) :
    LocalQuadraticModel (fun x => f x+g x) p := by
  obtain ⟨A,hA,r,hr,M,hM,hf⟩ := hf
  obtain ⟨B,hB,s,hs,N,hN,hg⟩ := hg
  refine ⟨A+B,hA.add hB,min r s,lt_min hr hs,M+N,add_nonneg hM hN,fun x hx => ?_⟩
  have he : (f x+g x)-(f p+g p)-(A+B) (x-p)=
      (f x-f p-A (x-p))+(g x-g p-B (x-p)) := by rw [ContinuousLinearMap.add_apply]; abel
  rw [he,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf _ (hx.trans (min_le_left _ _)))
    (hg _ (hx.trans (min_le_right _ _))))

theorem LocalQuadraticModel.neg {f : E→F} {p : E} (hf : LocalQuadraticModel f p) :
    LocalQuadraticModel (fun x => -f x) p := by
  obtain ⟨A,hA,r,hr,M,hM,hf⟩ := hf
  refine ⟨-A,hA.neg,r,hr,M,hM,fun x hx => ?_⟩
  have he : -f x-(-f p)-(-A) (x-p)= -(f x-f p-A (x-p)) := by
    rw [ContinuousLinearMap.neg_apply]; abel
  rw [he,norm_neg]
  exact hf x hx

theorem LocalQuadraticModel.sub {f g : E→F} {p : E}
    (hf : LocalQuadraticModel f p) (hg : LocalQuadraticModel g p) :
    LocalQuadraticModel (fun x => f x-g x) p := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem LocalQuadraticModel.prod {f : E→F} {g : E→G} {p : E}
    (hf : LocalQuadraticModel f p) (hg : LocalQuadraticModel g p) :
    LocalQuadraticModel (fun x => (f x,g x)) p := by
  obtain ⟨A,hA,r,hr,M,hM,hf⟩ := hf
  obtain ⟨B,hB,s,hs,N,hN,hg⟩ := hg
  refine ⟨A.prod B,hA.prodMk hB,min r s,lt_min hr hs,max M N,hM.trans (le_max_left _ _),fun x hx => ?_⟩
  change max ‖f x-f p-A (x-p)‖ ‖g x-g p-B (x-p)‖≤_
  exact max_le ((hf _ (hx.trans (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    ((hg _ (hx.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

theorem LocalQuadraticModel.comp {f : E→F} {g : F→G} {p : E}
    (hg : LocalQuadraticModel g (f p)) (hf : LocalQuadraticModel f p) :
    LocalQuadraticModel (g ∘ f) p := by
  obtain ⟨A,hA,r,hr,M,hM,hf⟩ := hf
  obtain ⟨B,hB,s,hs,N,hN,hg⟩ := hg
  let L := ‖A‖+M
  have hL : 0≤L := add_nonneg (norm_nonneg _) hM
  have hL₁ : 0<L+1 := by linarith only [hL]
  refine ⟨B.comp A,hB.comp p hA,min (min r 1) (s/(L+1)),
    lt_min (lt_min hr zero_lt_one) (div_pos hs hL₁),N*L^2+‖B‖*M,by positivity,fun x hx => ?_⟩
  have hrx := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₁x := hx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLx : ‖f x-f p‖≤L*‖x-p‖ := by
    have hh := norm_add_le (f x-f p-A (x-p)) (A (x-p))
    rw [sub_add_cancel] at hh
    refine hh.trans ((add_le_add (hf _ hrx) (A.le_opNorm _)).trans ?_)
    have hsq : ‖x-p‖^2≤‖x-p‖ := by
      rw [pow_two]; exact mul_le_of_le_one_right (norm_nonneg _) h₁x
    exact (add_le_add (mul_le_mul_of_nonneg_left hsq hM) le_rfl).trans_eq (by dsimp [L]; ring)
  have hsx : ‖f x-f p‖≤s := by
    apply hLx.trans
    have hh := (le_div_iff₀ hL₁).1 (hx.trans (min_le_right _ _))
    nlinarith only [hh,norm_nonneg (x-p)]
  change ‖g (f x)-g (f p)-B (A (x-p))‖≤_
  have he : g (f x)-g (f p)-B (A (x-p))=
      (g (f x)-g (f p)-B (f x-f p))+B (f x-f p-A (x-p)) := by
    simp only [map_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  refine (add_le_add ((hg _ hsx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hLx 2) hN))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf _ hrx) (norm_nonneg _)))).trans_eq ?_
  ring

theorem LocalQuadraticModel.bilinear {b : E×F→G} (hb : IsBoundedBilinearMap ℝ b) (p : E×F) :
    LocalQuadraticModel b p := by
  obtain ⟨C,hC,hbB⟩ := hb.bound
  refine ⟨hb.deriv p,hb.hasFDerivAt p,1,one_pos,C,hC.le,fun x _ => ?_⟩
  have he : b x-b p-hb.deriv p (x-p)=b ((x-p).1,(x-p).2) := by
    rcases p with ⟨p₁,p₂⟩
    rcases x with ⟨x₁,x₂⟩
    simp only [Prod.mk_sub_mk,IsBoundedBilinearMap.deriv_apply,hb.map_sub_left,hb.map_sub_right]
    abel
  rw [he]
  refine (hbB _ _).trans ?_
  rw [mul_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_fst_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _)) hC.le

theorem LocalQuadraticModel.inv {p : ℝ} (hp : p≠0) :
    LocalQuadraticModel (fun x : ℝ => x⁻¹) p := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight (-((p^2)⁻¹))
  have hA : HasFDerivAt (fun x : ℝ => x⁻¹) A p := (hasDerivAt_inv hp).hasFDerivAt
  have hp' : 0 < |p| := abs_pos.mpr hp
  refine ⟨A,hA,|p|/2,half_pos hp',2/|p|^3,by positivity,fun x hx => ?_⟩
  rw [Real.norm_eq_abs] at hx
  have hx' : |p|/2 ≤ |x| := by
    have h := abs_add_le (p-x) x
    rw [sub_add_cancel,abs_sub_comm p x] at h
    linarith only [h,hx]
  have hx0 : x≠0 := abs_pos.mp ((half_pos hp').trans_le hx')
  have he : x⁻¹-p⁻¹-A (x-p)=(x-p)^2/(x*p^2) := by
    change x⁻¹-p⁻¹-(x-p)*(-((p^2)⁻¹))=_
    field_simp
    ring
  rw [he,Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_pow,Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right hx' (sq_nonneg |p|))).trans_eq ?_
  field_simp [hp'.ne']
  <;> ring

#print axioms LocalQuadraticModel.comp
#print axioms LocalQuadraticModel.bilinear
#print axioms LocalQuadraticModel.inv
end
end FeigenbaumTangency
