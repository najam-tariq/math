import NT.Analysis.CrackSupport.Neumann

namespace MumfordShah

open Set Real

noncomputable def cothR (x : ℝ) : ℝ := cosh x / sinh x

noncomputable def coshPiece (A q o : ℝ) : Piece where
  f x := A*cosh (q*(x-o))
  d x := A*q*sinh (q*(x-o))
  derivative x := by
    have h := (((hasDerivAt_id x).sub_const o).const_mul q).cosh.const_mul A
    convert h using 1; simp; ring
  continuous_d := by fun_prop

noncomputable def sinhPiece (A q o : ℝ) : Piece where
  f x := A*sinh (q*(x-o))
  d x := A*q*cosh (q*(x-o))
  derivative x := by
    have h := (((hasDerivAt_id x).sub_const o).const_mul q).sinh.const_mul A
    convert h using 1; simp; ring
  continuous_d := by fun_prop

theorem coshPiece_homogeneous (A q o x : ℝ) :
    HasDerivAt (coshPiece A q o).d (q^2*(coshPiece A q o).f x) x := by
  have h := (((hasDerivAt_id x).sub_const o).const_mul q).sinh.const_mul (A*q)
  convert h using 1; simp [coshPiece]; ring

theorem sinhPiece_homogeneous (A q o x : ℝ) :
    HasDerivAt (sinhPiece A q o).d (q^2*(sinhPiece A q o).f x) x := by
  have h := (((hasDerivAt_id x).sub_const o).const_mul q).cosh.const_mul (A*q)
  convert h using 1; simp [sinhPiece]; ring

theorem correction_fitted {μ a b : ℝ} {G : ℝ → ℝ} {u w : Piece}
    (hu : Fitted μ G u a b) (hw : ∀ x ∈ uIcc a b, HasDerivAt w.d (μ^2*w.f x) x) :
    Fitted μ G (u.add w) a b := by
  intro x hx
  convert (hu x hx).add (hw x hx) using 1
  dsimp [Piece.add]
  ring

theorem correction_saving {μ a b : ℝ} {G : ℝ → ℝ} (hG : Continuous G) {u w : Piece}
    (hu : Fitted μ G u a b) (hw : ∀ x ∈ uIcc a b, HasDerivAt w.d (μ^2*w.f x) x)
    (ha : u.d a+w.d a=0) (hb : u.d b+w.d b=0) :
    bulk μ a b G u-bulk μ a b G (u.add w) = w.f b*w.d b-w.f a*w.d a := by
  have hi := bulk_add_identity hG hu w
  rw [homogeneous_energy hw] at hi
  rw [show u.d a = -w.d a by linarith only [ha],
      show u.d b = -w.d b by linarith only [hb]] at hi
  linarith only [hi, show 2*(-w.d b*w.f b - -w.d a*w.f a) =
    -2*(w.f b*w.d b-w.f a*w.d a) by ring]

/-- Equation (1), with two genuine neighbors in the original cut list.
The two new fits solve the Neumann problems and minimize the smooth-piece
bulk energy. Both the saving and the jump are computed from the same fits. -/
theorem insert_cut_between {μ a c b : ℝ} (hm : 0<μ) (ha : a<c) (hb : c<b)
    {G : ℝ→ℝ} (hG : Continuous G) {u : Piece} (hu : Fitted μ G u a b)
    (hua : u.d a=0) (hub : u.d b=0) :
    let v := u.d c
    let S := cothR (μ*(c-a)) + cothR (μ*(b-c))
    ∃ fL fR : Piece,
      Fitted μ G fL a c ∧ Fitted μ G fR c b ∧
      (∀ f : Piece, bulk μ a c G fL ≤ bulk μ a c G f) ∧
      (∀ f : Piece, bulk μ c b G fR ≤ bulk μ c b G f) ∧
      bulk μ a b G u - (bulk μ a c G fL+bulk μ c b G fR) = v^2*S/μ ∧
      |fR.f c-fL.f c| = |v| *S/μ := by
  dsimp
  let v := u.d c
  let X := μ*(c-a)
  let Y := μ*(b-c)
  have hX : 0<X := mul_pos hm (sub_pos.mpr ha)
  have hY : 0<Y := mul_pos hm (sub_pos.mpr hb)
  have hx : sinh X ≠ 0 := (sinh_pos_iff.mpr hX).ne'
  have hy : sinh Y ≠ 0 := (sinh_pos_iff.mpr hY).ne'
  let L := coshPiece (-v/(μ*sinh X)) μ a
  let R := coshPiece (v/(μ*sinh Y)) (-μ) b
  have hLa : L.d a = 0 := by simp [L,coshPiece]
  have hRb : R.d b = 0 := by simp [R,coshPiece]
  have hLc : L.d c = -v := by
    change -v/(μ*sinh X)*μ*sinh X = -v
    field_simp
  have hRc : R.d c = -v := by
    have harg : -μ*(c-b)=Y := by dsimp [Y]; ring
    change v/(μ*sinh Y)*(-μ)*sinh (-μ*(c-b)) = -v
    rw [harg]
    field_simp
  have hLval : L.f c = -v*cothR X/μ := by
    change -v/(μ*sinh X)*cosh X = _
    unfold cothR
    field_simp
  have hRval : R.f c = v*cothR Y/μ := by
    have harg : -μ*(c-b)=Y := by dsimp [Y]; ring
    change v/(μ*sinh Y)*cosh (-μ*(c-b)) = _
    rw [harg]
    unfold cothR
    field_simp
  have hLu : Fitted μ G u a c := by
    intro x hx'
    rw [uIcc_of_le ha.le] at hx'
    apply hu
    rw [uIcc_of_le (ha.trans hb).le]
    exact ⟨hx'.1,hx'.2.trans hb.le⟩
  have hRu : Fitted μ G u c b := by
    intro x hx'
    rw [uIcc_of_le hb.le] at hx'
    apply hu
    rw [uIcc_of_le (ha.trans hb).le]
    exact ⟨ha.le.trans hx'.1,hx'.2⟩
  have hLhom (x : ℝ) (_ : x∈uIcc a c) :
      HasDerivAt L.d (μ^2*L.f x) x := coshPiece_homogeneous _ _ _ x
  have hRhom (x : ℝ) (_ : x∈uIcc c b) :
      HasDerivAt R.d (μ^2*R.f x) x := by
    simpa only [neg_sq] using coshPiece_homogeneous (v/(μ*sinh Y)) (-μ) b x
  have hL0a : (u.add L).d a=0 := by simp [Piece.add,hua,hLa]
  have hL0c : (u.add L).d c=0 := by simp [Piece.add,hLc,v]
  have hR0c : (u.add R).d c=0 := by simp [Piece.add,hRc,v]
  have hR0b : (u.add R).d b=0 := by simp [Piece.add,hub,hRb]
  have hL := correction_fitted hLu hLhom
  have hR := correction_fitted hRu hRhom
  refine ⟨u.add L,u.add R,hL,hR,?_,?_,?_,?_⟩
  · intro f
    have hh := neumann_excess hG hL hL0a hL0c f
    linarith only [hh,defectEnergy_nonneg (μ:=μ) ha.le (f.sub (u.add L))]
  · intro f
    have hh := neumann_excess hG hR hR0c hR0b f
    linarith only [hh,defectEnergy_nonneg (μ:=μ) hb.le (f.sub (u.add R))]
  · have hsL := correction_saving hG hLu hLhom hL0a hL0c
    have hsR := correction_saving hG hRu hRhom hR0c hR0b
    rw [hLa,hLc,hLval,mul_zero,sub_zero] at hsL
    rw [hRb,hRc,hRval,mul_zero,zero_sub] at hsR
    rw [← bulk_split (c:=c) hG]
    change _ = v^2*(cothR X+cothR Y)/μ
    linear_combination hsL + hsR
  · simp only [Piece.add]
    rw [show u.f c+R.f c-(u.f c+L.f c) = R.f c-L.f c by ring,hLval,hRval]
    change _ = |v| *(cothR X+cothR Y)/μ
    have hS : 0 < cothR X+cothR Y :=
      add_pos (div_pos (cosh_pos X) (sinh_pos_iff.mpr hX))
        (div_pos (cosh_pos Y) (sinh_pos_iff.mpr hY))
    rw [show v*cothR Y/μ - (-v*cothR X/μ) = v*(cothR X+cothR Y)/μ by ring,
      abs_div,abs_mul,abs_of_pos hm,abs_of_pos hS]

/-- Equation (1), for the first cut of an uncut twisted circle.
The cut is the seam of a lift of length b-a, and v is the common seam derivative. -/
theorem insert_first_cut {μ a b : ℝ} (hm : 0<μ) (hab : a<b) {G : ℝ→ℝ}
    (hG : Continuous G) {u : Piece} (hu : Fitted μ G u a b) (hd : u.d b=u.d a)
    (htwist : u.f b-u.f a=G b-G a) :
    let v := u.d a
    let S := 2*tanh (μ*(b-a)/2)
    ∃ f : Piece,
      Fitted μ G f a b ∧ (∀ z : Piece, bulk μ a b G f ≤ bulk μ a b G z) ∧
      bulk μ a b G u - bulk μ a b G f = v^2*S/μ ∧
      |f.f b-f.f a-(G b-G a)| = |v| *S/μ := by
  dsimp
  let v := u.d a
  let T := μ*(b-a)/2
  let o := (a+b)/2
  let w := sinhPiece (-v/(μ*cosh T)) μ o
  have hca : cosh T≠0 := (cosh_pos _).ne'
  have ha : μ*(a-o) = -T := by dsimp [T,o]; ring
  have hb : μ*(b-o) = T := by dsimp [T,o]; ring
  have hda : w.d a = -v := by
    change -v/(μ*cosh T)*μ*cosh (μ*(a-o)) = _
    rw [ha,cosh_neg]
    field_simp
  have hdb : w.d b = -v := by
    change -v/(μ*cosh T)*μ*cosh (μ*(b-o)) = _
    rw [hb]
    field_simp
  have hva : w.f a = v*tanh T/μ := by
    change -v/(μ*cosh T)*sinh (μ*(a-o)) = _
    rw [ha,sinh_neg,tanh_eq_sinh_div_cosh]
    field_simp
  have hvb : w.f b = -v*tanh T/μ := by
    change -v/(μ*cosh T)*sinh (μ*(b-o)) = _
    rw [hb,tanh_eq_sinh_div_cosh]
    field_simp
  have hw (x : ℝ) (_ : x∈uIcc a b) :
      HasDerivAt w.d (μ^2*w.f x) x := sinhPiece_homogeneous _ _ _ x
  have h0a : (u.add w).d a=0 := by simp [Piece.add,hda,v]
  have h0b : (u.add w).d b=0 := by simp [Piece.add,hdb,hd,v]
  have hf := correction_fitted hu hw
  refine ⟨u.add w,hf,?_,?_,?_⟩
  · intro f
    have hh := neumann_excess hG hf h0a h0b f
    linarith only [hh,defectEnergy_nonneg (μ:=μ) hab.le (f.sub (u.add w))]
  · rw [correction_saving hG hu hw h0a h0b,hda,hdb,hva,hvb]
    change _ = v^2*(2*tanh T)/μ
    ring
  · simp only [Piece.add]
    rw [show u.f b+w.f b-(u.f a+w.f a)-(G b-G a)=w.f b-w.f a by linarith only [htwist],
      hva,hvb]
    change _=|v| *(2*tanh T)/μ
    have hT : 0 < T := div_pos (mul_pos hm (sub_pos.mpr hab)) (by norm_num)
    have hS : 0 < 2*tanh T := by
      rw [tanh_eq_sinh_div_cosh]
      exact mul_pos (by norm_num) (div_pos (sinh_pos_iff.mpr hT) (cosh_pos T))
    rw [show -v*tanh T/μ-v*tanh T/μ = (-v)*(2*tanh T)/μ by ring,
      abs_div,abs_mul,abs_of_pos hm,abs_neg,abs_of_pos hS]

#print axioms insert_cut_between
#print axioms insert_first_cut

end MumfordShah
