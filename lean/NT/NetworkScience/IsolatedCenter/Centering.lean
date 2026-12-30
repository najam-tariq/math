import NT.NetworkScience.IsolatedCenter.Dynamics

namespace Flock

open Set Finset ComplexConjugate

noncomputable section

def total (q : Config) : ℂ := ∑ i, q i

theorem total_sub (a b : Config) : total (a-b)=total a-total b := by
  simp only [total,Pi.sub_apply,sum_sub_distrib]

theorem total_neg (a : Config) : total (-a)= -total a := by
  simp only [total,Pi.neg_apply,sum_neg_distrib]

def constant (z : ℂ) : Config := fun _=>z

theorem total_dot (q : Config) (b : ℂ) : dot q (constant b)=bil (total q) b := by
  rw [dot,bil_comm,total,bil_sum]
  exact sum_congr rfl (fun i _=>bil_comm _ _)

theorem V_translation (q : Config) (z : ℂ) : publishedV (q+constant z)=publishedV q := by
  unfold publishedV
  congr 1
  refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
  simp only [Pi.add_apply,constant,add_sub_add_right_eq_sub]

theorem gradient_total {lam : ℝ} {q G : Config}
    (hU : HasFDerivAt (publishedU lam) (fderiv ℝ (publishedU lam) q) q)
    (hG : ∀ a, fderiv ℝ (publishedU lam) q a=dot G a) :
    total G=(lam:ℂ)*total q := by
  have h (b : ℂ) : bil (total G) b=lam*bil (total q) b := by
    let w := constant b
    let line (t : ℝ) := q+t • w
    have h0 : line 0=q := by
      funext i
      change q i+(0:ℝ) • w i=q i
      simp [Complex.real_smul]
    have hline : HasDerivAt line w 0 := by
      simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add q
    have hv : HasFDerivAt (publishedU lam) (fderiv ℝ (publishedU lam) q) (line 0) := h0.symm ▸ hU
    have hder := hv.comp_hasDerivAt 0 hline
    have hJ := hasDerivAt_J hline
    rw [h0] at hJ
    have he : (fun t=> publishedV q+lam*J (line t)) = publishedU lam ∘ line := by
      funext t
      unfold publishedU
      simp only [Function.comp_apply,line]
      rw [show t • w = constant ((t:ℂ)*b) by
        funext i; simp [w,constant,Complex.real_smul],V_translation]
    have hother := (hJ.const_mul lam).const_add (publishedV q)
    change HasDerivAt (fun t=>publishedV q+lam*J (line t)) _ 0 at hother
    rw [he] at hother
    have hresult := hder.unique hother
    simpa only [hG,w,total_dot] using hresult
  apply Complex.ext
  · simpa [bil,Complex.mul_re] using h 1
  · simpa [bil,Complex.mul_re,Complex.mul_im] using h Complex.I

theorem damping_total (c₂ : ℝ) (q v : Config) :
    total (damping c₂ q v)=(c₂:ℂ)*total v := by
  let g (i j : Agent) := ((influence q i j):ℂ)*(v i-v j)
  have he (i j : Agent) : g j i= -g i j := by
    simp only [g,influence_symm q j i]
    ring
  have hsum : (∑ i : Agent, ∑ j : Agent, g i j)=0 := by
    have h := Finset.sum_comm (s:=(Finset.univ : Finset Agent))
      (t:=(Finset.univ : Finset Agent)) (f:=g)
    have hh : (∑ i : Agent, ∑ j : Agent, g j i) = -(∑ i : Agent, ∑ j : Agent, g i j) := by
      calc
        _ = ∑ i : Agent, ∑ j : Agent, -g i j :=
          sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>he i j))
        _ = _ := by simp only [sum_neg_distrib]
    have hre := congrArg Complex.re (h.trans hh)
    have him := congrArg Complex.im (h.trans hh)
    rw [Complex.neg_re] at hre
    rw [Complex.neg_im] at him
    apply Complex.ext
    · rw [Complex.zero_re]; linarith
    · rw [Complex.zero_im]; linarith
  unfold total
  simp only [damping,show ∀ i j, ((influence q i j):ℂ)*(v i-v j) = g i j from fun _ _=>rfl,
    sum_add_distrib,←mul_sum,hsum,add_zero]

theorem hasDerivAt_total {f : ℝ→Config} {a : Config} {t : ℝ}
    (hf : HasDerivAt f a t) : HasDerivAt (fun s=>total (f s)) (total a) t := by
  have hi (i : Agent) : HasDerivAt (fun s=>f s i) (a i) t := by
    let L : Config →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact L.hasFDerivAt.comp_hasDerivAt t hf
  simpa only [total,Finset.sum_apply] using
    (HasDerivAt.sum (u:=(Finset.univ : Finset Agent)) (fun i _=>hi i))

def CenteredState (x : State) : Prop := CentersAtOrigin x.1 ∧ CentersAtOrigin x.2

def centerEnergy (lam : ℝ) (s : State) : ℝ :=
  lam/2 * ‖total s.1‖^2+‖total s.2‖^2/2

theorem centerEnergy_cont (lam : ℝ) : Continuous (centerEnergy lam) := by
  have h : Continuous total := continuous_finset_sum _ (fun i _=>continuous_apply i)
  exact (continuous_const.mul (((h.comp continuous_fst).norm).pow 2)).add
    (((h.comp continuous_snd).norm.pow 2).div_const _)

theorem centering_preserved {lam c₂ T : ℝ} (hlam : 0 < lam) (hc₂ : 0 ≤ c₂) (hT : 0 ≤ T)
    {s : ℝ→State} (hs : StructuralSegment lam c₂ T s) (hcenter : CenteredState (s 0)) :
    ∀ t ∈ Icc (0:ℝ) T, CenteredState (s t) := by
  have hder (t : ℝ) (ht : t∈Ioo (0:ℝ) T) :
      HasDerivAt (fun a=>centerEnergy lam (s a)) (-(c₂*‖total (s t).2‖^2)) t := by
    obtain ⟨g,hU,hg,hq,hv⟩ := hs.2 t ht
    have hGt := gradient_total hU hg
    have hsum := hasDerivAt_total hv
    rw [total_sub,total_neg,hGt,damping_total] at hsum
    have hdq := (hasDerivAt_sqNorm (hasDerivAt_total hq)).const_mul (lam/2)
    have hdv := (hasDerivAt_sqNorm hsum).div_const 2
    have he := hdq.add hdv
    rw [bil_sub] at he
    have hneg (a b : ℂ) : bil a (-b)= -bil a b := by simp [bil,mul_neg]
    rw [hneg,bil_mul,bil_mul,bil_self,bil_comm (total (s t).2) (total (s t).1)] at he
    convert he using 1
    ring
  have hanti : AntitoneOn (fun t=>centerEnergy lam (s t)) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ((centerEnergy_cont lam).comp_continuousOn hs.1)
    · rw [interior_Icc]
      exact fun t ht=>(hder t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change deriv (fun a=>centerEnergy lam (s a)) t ≤ 0
      rw [(hder t ht).deriv]
      exact neg_nonpos.mpr (mul_nonneg hc₂ (sq_nonneg _))
  have hzero : centerEnergy lam (s 0)=0 := by
    have hq : total (s 0).1=0 := hcenter.1
    have hv : total (s 0).2=0 := hcenter.2
    simp [centerEnergy,hq,hv]
  intro t ht
  have h := hanti (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩) ht ht.1
  change centerEnergy lam (s t) ≤ centerEnergy lam (s 0) at h
  rw [hzero] at h
  unfold centerEnergy at h
  have hq : lam/2*‖total (s t).1‖^2=0 :=
    le_antisymm (by linarith [sq_nonneg ‖total (s t).2‖]) (by positivity)
  have hv : ‖total (s t).2‖^2=0 :=
    le_antisymm (by linarith [sq_nonneg ‖total (s t).2‖,hq]) (sq_nonneg _)
  have hq' := (mul_eq_zero.mp hq).resolve_left (by positivity : lam/2≠0)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hq'),norm_eq_zero.mp (sq_eq_zero_iff.mp hv)⟩

#print axioms centering_preserved
end
end Flock
