import Witness.AppendixASuperstableCenter
import Witness.FirstNewRoots
import Witness.RepellingDouble

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

theorem marked_graph_inside {f X : ℝ→ℝ} {c d p : ℝ} {k : ℕ} {I : Set ℝ}
    (h : AppendixAShape f c d) (hk : 1<k) (hI : IsPreconnected I) (hp : p∈I)
    (hX : ContinuousOn X I) (hc : X p=c)
    (hper : ∀ a∈I, minimalPeriod (fun x => a*f x) (X a)=k) :
    ∀ a∈I, X a∈Ioo (0:ℝ) 1 := by
  have avoid (a : ℝ) (ha : a∈I) : X a≠0 ∧ X a≠1 := by
    let F := fun x => a*f x
    have h0 : IsPeriodicPt F 1 0 := by simp [IsPeriodicPt,IsFixedPt,F,h.left_zero]
    have hl := h0.minimalPeriod_le (by decide : 0<1)
    have hm : minimalPeriod F (X a)=k := hper a ha
    have h1 : minimalPeriod F (F (X a))=k :=
      (minimalPeriod_apply (minimalPeriod_pos_iff_mem_periodicPts.mp
        ((by omega : 0<k).trans_eq hm.symm))).trans hm
    constructor
    · intro he
      rw [he] at hm
      exact hk.not_ge (hm.symm.trans_le hl)
    · intro he
      rw [he,show F 1=0 by simp [F,h.right_zero]] at h1
      exact hk.not_ge (h1.symm.trans_le hl)
  intro a ha
  have hpeak : X p∈Ioo (0:ℝ) 1 := hc.symm ▸ h.peak_interior
  constructor
  · by_contra! hh
    obtain ⟨b,hb,he⟩ := hI.intermediate_value ha hp hX
      (show (0:ℝ)∈Icc (X a) (X p) from ⟨hh,hpeak.1.le⟩)
    exact (avoid b hb).1 he
  · by_contra! hh
    obtain ⟨b,hb,he⟩ := hI.intermediate_value hp ha hX
      (show (1:ℝ)∈Icc (X p) (X a) from ⟨hpeak.2.le,hh⟩)
    exact (avoid b hb).2 he

private theorem branch_inside {f X : ℝ→ℝ} {c d p u : ℝ} {k : ℕ}
    (h : AppendixAShape f c d) (hk : 1<k) (hX : ContinuousOn X (Icc p u)) (hc : X p=c)
    (hper : ∀ a∈Icc p u, minimalPeriod (fun x => a*f x) (X a)=k) :
    ∀ a∈Icc p u, X a∈Ioo (0:ℝ) 1 := by
  intro a ha
  exact marked_graph_inside h hk isPreconnected_Icc
    (left_mem_Icc.mpr (ha.1.trans ha.2)) hX hc hper a ha

private theorem same_side_derivatives {f : ℝ→ℝ} {c d x y : ℝ}
    (h : AppendixAShape f c d) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (he : c ∉ uIcc x y) : 0≤deriv f x*deriv f y := by
  have hL (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) (hle : z<c) : 0≤deriv f z := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hle)]
    exact h.increasing.monotoneOn.derivWithin_nonneg
  have hR (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) (hle : c<z) : deriv f z≤0 := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hle hz.2)]
    exact h.decreasing.antitoneOn.derivWithin_nonpos
  rcases lt_or_ge x c with hl|hr
  · exact mul_nonneg (hL x hx hl) (hL y hy (lt_of_not_ge fun hcy =>
      he (mem_uIcc.mpr (.inl ⟨hl.le,hcy⟩))))
  · have hcy := lt_of_not_ge fun hyc => he (mem_uIcc.mpr (.inr ⟨hyc,hr⟩))
    have hcx := lt_of_not_ge fun hxc => he (mem_uIcc.mpr (.inl ⟨hxc,hcy.le⟩))
    exact mul_nonneg_of_nonpos_of_nonpos (hR x hx hcx) (hR y hy hcy)

/-- Compare itineraries that differ just in the first symbol. Stationary
points off the peak can erase a sign but cannot reverse the inequality. -/
theorem opposite_mark_product {f : ℝ→ℝ} {c d x y p w : ℝ} {k : ℕ}
    (h : AppendixAShape f c d) (hk : 0<k)
    (hp : p∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (hopp : (x-c)*(y-c)<0)
    (hside : ∀ j : ℕ, 0<j → j<k →
      c ∉ uIcc (((fun z => p*f z)^[j]) x) (((fun z => w*f z)^[j]) y)) :
    deriv ((fun z => p*f z)^[k]) x * deriv ((fun z => w*f z)^[k]) y≤0 := by
  let F := fun a z => a*f z
  have hmap (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) : MapsTo (F a) (Ioo 0 1) (Ioo 0 1) := by
    intro z hz
    have hle : f z≤1 := by
      by_cases e : z=c
      · rw [e,h.peak_value]
      exact (h.strict_peak _ (Ioo_subset_Icc_self hz) e).le
    exact ⟨mul_pos ha.1 (h.interior_positive _ hz),
      (mul_le_of_le_one_right ha.1.le hle).trans_lt ha.2⟩
  have hL (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) (hle : z<c) : 0≤deriv f z := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hle)]
    exact h.increasing.monotoneOn.derivWithin_nonneg
  have hR (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) (hle : c<z) : deriv f z≤0 := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hle hz.2)]
    exact h.decreasing.antitoneOn.derivWithin_nonpos
  have hsign : deriv f x*deriv f y≤0 := by
    rcases mul_neg_iff.mp hopp with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (hR x hx (sub_pos.mp h1)) (hL y hy (sub_neg.mp h2))
    · exact mul_nonpos_of_nonneg_of_nonpos (hL x hx (sub_neg.mp h1)) (hR y hy (sub_pos.mp h2))
  let D := fun j => deriv ((F p)^[j]) x * deriv ((F w)^[j]) y
  have hstep (j : ℕ) (a z : ℝ) :
      deriv ((F a)^[j+1]) z=a*deriv f (((F a)^[j]) z)*deriv ((F a)^[j]) z := by
    have hf : Differentiable ℝ (F a) :=
      (h.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul a
    rw [iterate_succ',deriv_comp z (hf _) (hf.iterate j _)]
    exact congrArg (fun r => r*deriv ((F a)^[j]) z) (deriv_const_mul_field a)
  have hD (j : ℕ) (hj : j+1≤k) : D (j+1)≤0 := by
    induction j with
    | zero =>
      simp only [D,Nat.zero_add,iterate_one,F,deriv_const_mul_field]
      convert mul_nonpos_of_nonneg_of_nonpos (mul_pos hp.1 hw.1).le hsign using 1
      ring
    | succ j ih =>
      have hs := same_side_derivatives h ((hmap p hp).iterate (j+1) hx)
        ((hmap w hw).iterate (j+1) hy) (hside (j+1) (by omega) (by omega))
      have ht := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_pos hp.1 hw.1).le hs) (ih (by omega))
      unfold D at ht ⊢
      rw [hstep (j+1) p,hstep (j+1) w]
      convert ht using 1
      ring
  have he := hD (k-1) (by omega)
  rw [Nat.sub_add_cancel hk] at he
  exact he

#print axioms marked_graph_inside
#print axioms opposite_mark_product

private theorem first_minus_one {p u : ℝ} {D : ℝ→ℝ} (hpu : p<u)
    (hC : ContinuousOn D (Icc p u)) (hp : D p=0) (hu : D u< -1)
    (hN : ∀ a∈Ioc p u, D a≤0) :
    ∃ v∈Ioo p u, D v= -1 ∧ ∀ a∈Ico p v, |D a|<1 := by
  let S := Icc p u ∩ D ⁻¹' {(-1:ℝ)}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hC.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨w,hw,heq⟩ := intermediate_value_Icc' hpu.le hC
    (show (-1:ℝ)∈Icc (D u) (D p) from ⟨hu.le,by rw [hp]; norm_num⟩)
  obtain ⟨v,hv⟩ := hS.exists_isLeast ⟨w,hw,heq⟩
  have he : D v= -1 := hv.1.2
  have hlt : p<v := lt_of_le_of_ne hv.1.1.1 (by intro e; rw [←e,hp] at he; norm_num at he)
  have hltu := hv.1.1.2.lt_of_ne (by intro e; rw [e] at he; exact hu.ne he)
  refine ⟨v,⟨hlt,hltu⟩,he,?_⟩
  intro a ha
  have hs : Icc p a⊆Icc p u := Icc_subset_Icc_right (ha.2.le.trans hv.1.1.2)
  rcases ha.1.eq_or_lt with e|hlt'
  · rw [←e,hp,abs_zero]; exact zero_lt_one
  rw [abs_of_nonpos (hN a ⟨hlt',ha.2.le.trans hv.1.1.2⟩)]
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' ha.1 (hC.mono hs)
    (show (-1:ℝ)∈Icc (D a) (D p) from ⟨by linarith,by linarith⟩)
  exact ha.2.not_ge ((hv.2 (show b∈S from ⟨hs hb,hb'⟩)).trans hb.2)

/-- All intermediate orbit points keep their side of the unique peak.
Thus the multiplier has the weak sign of its nonzero endpoint value.
Off-peak stationary points need not be excluded. -/
theorem first_neutral_on_branch {f X : ℝ→ℝ} {c d p u b : ℝ} {k : ℕ}
    (h : AppendixAShape f c d) (hk : 1<k) (hp : 0<p) (hu : u∈Ioo p b) (hb : b<1)
    (hfirst : firstNewAfter (fun a x => a*f x) c (k*2) p b)
    (hX : ContinuousOn X (Icc p u)) (hc : X p=c)
    (hper : ∀ a∈Icc p u, minimalPeriod (fun x => a*f x) (X a)=k)
    (hend : deriv ((fun x => u*f x)^[k]) (X u)< -1) :
    ∃ v∈Ioo p u, deriv ((fun x => v*f x)^[k]) (X v)= -1 ∧
      ∀ a∈Ico p v, |deriv ((fun x => a*f x)^[k]) (X a)|<1 := by
  let F := fun a x => a*f x
  let I := Icc p u
  let Y := fun j a => ((F a)^[j]) (X a)
  let D := fun j a => deriv ((F a)^[j]) (X a)
  have hpos (a : ℝ) (ha : a∈I) : 0<a := hp.trans_le ha.1
  have huI : u∈I := right_mem_Icc.mpr hu.1.le
  have hY (j : ℕ) : ContinuousOn (Y j) I ∧ ∀ a∈I, Y j a∈Ioo (0:ℝ) 1 := by
    induction j with
    | zero => exact ⟨hX,branch_inside h hk hX hc hper⟩
    | succ j ih =>
      have eq : Y (j+1)=fun a => a*f (Y j a) := funext fun a => iterate_succ_apply' _ _ _
      rw [eq]
      refine ⟨continuousOn_id.mul (h.smooth.continuous.comp_continuousOn ih.1),?_⟩
      intro a ha
      have hle : f (Y j a)≤1 := by
        by_cases e : Y j a=c
        · rw [e,h.peak_value]
        exact (h.strict_peak _ (Ioo_subset_Icc_self (ih.2 a ha)) e).le
      exact ⟨mul_pos (hpos a ha) (h.interior_positive _ (ih.2 a ha)),
        (mul_le_of_le_one_right (hpos a ha).le hle).trans_lt (ha.2.trans_lt (hu.2.trans hb))⟩
  have hSide (j : ℕ) (a : ℝ) (ha : a∈Ioc p u) : c ∉ uIcc (Y j a) (Y j u) := by
    intro he
    have hs : Icc a u⊆I := Icc_subset_Icc ha.1.le le_rfl
    have ht : uIcc a u⊆I := by rwa [uIcc_of_le ha.2]
    obtain ⟨q,hq,hqe⟩ := intermediate_value_uIcc ((hY j).1.mono ht) he
    have hqI := ht hq
    rw [uIcc_of_le ha.2] at hq
    have hqper : IsPeriodicPt (F q) k (X q) := by
      rw [←hper q hqI]
      exact isPeriodicPt_minimalPeriod _ _
    have hq' : IsPeriodicPt (F q) (k*2) (Y j q) := (hqper.apply_iterate j).mul_const 2
    rw [hqe] at hq'
    exact (hq.2.trans_lt hu.2).not_ge (hfirst.2 ⟨ha.1.trans_le hq.1,hq'⟩)
  have hd := h.smooth.differentiable (by simp [shapeSmoothOrder])
  have hStep (j : ℕ) (a : ℝ) : D (j+1) a=a*deriv f (Y j a)*D j a := by
    have hf : Differentiable ℝ (F a) := hd.const_mul a
    change deriv ((F a)^[j+1]) (X a)=_
    rw [iterate_succ',deriv_comp _ (hf _) (hf.iterate j _)]
    exact congrArg (fun r => r*D j a) (deriv_const_mul_field a)
  have hD (j : ℕ) : ContinuousOn (D j) I ∧ ∀ a∈Ioc p u, 0≤D j a*D j u := by
    induction j with
    | zero => simp [D,continuousOn_const]
    | succ j ih =>
      rw [show D (j+1)=fun a => a*deriv f (Y j a)*D j a from funext (hStep j)]
      have hd' := (contDiff_infty_iff_deriv.mp h.smooth).2.continuous
      refine ⟨(continuousOn_id.mul (hd'.comp_continuousOn (hY j).1)).mul ih.1,?_⟩
      intro a ha
      have haI := Ioc_subset_Icc_self ha
      have hsign := same_side_derivatives h ((hY j).2 a haI) ((hY j).2 u huI) (hSide j a ha)
      convert mul_nonneg (mul_nonneg (mul_nonneg (hpos a haI).le (hpos u huI).le) hsign)
        (ih.2 a ha) using 1
      ring
  have h0 : D k p=0 := by
    have hper0 := hper p (left_mem_Icc.mpr hu.1.le)
    rw [hc] at hper0
    have hp' : IsPeriodicPt (F p) k c := by rw [←hper0]; exact isPeriodicPt_minimalPeriod _ _
    unfold D
    rw [hc]
    exact (h.superstable_center (by omega : 0<k) hp').1.deriv
  have h1 : D k u< -1 := hend
  apply first_minus_one hu.1 (hD k).1 h0 h1
  intro a ha
  have hm := (hD k).2 a ha
  exact le_of_not_gt fun ha' => hm.not_gt (mul_neg_of_pos_of_neg ha' (h1.trans (by norm_num)))

/-- A genuine doubled orbit before the next center. The bound is one-sided;
the doubled orbit need not yet be identified with an attracting daughter. -/
theorem double_at_repelling_mark {f X : ℝ→ℝ} {c d p w : ℝ} {n : ℕ}
    (h : AppendixAShape f c d) (hk : 1<(2:ℕ)^n) (hp : p<w)
    (hX : ContinuousOn X (Icc p w)) (hc : X p=c)
    (hper : ∀ a∈Icc p w, minimalPeriod (fun x => a*f x) (X a)=2^n)
    (hd : deriv ((fun x => w*f x)^[2^n]) (X w)< -1) :
    ∃ y∈Ioo (0:ℝ) (X w), X w<((fun x => w*f x)^[2^n]) y ∧
      minimalPeriod (fun x => w*f x) y=2^(n+1) ∧
      deriv ((fun x => w*f x)^[2^(n+1)]) y≤1 := by
  let F := fun x => w*f x
  have hw := right_mem_Icc.mpr hp.le
  have hpos := (branch_inside h hk hX hc hper w hw).1
  have h0 : IsFixedPt F 0 := by simp [IsFixedPt,F,h.left_zero]
  have hfix : IsPeriodicPt F (2^n) (X w) := by
    rw [←hper w hw]
    exact isPeriodicPt_minimalPeriod _ _
  have hF : Differentiable ℝ F := (h.smooth.differentiable (by simp [shapeSmoothOrder])).const_mul w
  obtain ⟨y,hy,hup,hpair,hbound⟩ := straddling_pair (hF.iterate (2^n)) hpos
    (h0.iterate _) hfix hd
  obtain ⟨hmin,he⟩ := dyadic_pair_lifts_to_actual_period (f:=F) n hpair
  rw [←he] at hbound
  exact ⟨y,hy,hup,hmin,hbound⟩

#print axioms double_at_repelling_mark
#print axioms first_neutral_on_branch
end
end FeigenbaumTangency.LanfordFlipBox
