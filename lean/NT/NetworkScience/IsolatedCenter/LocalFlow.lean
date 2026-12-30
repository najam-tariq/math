import NT.NetworkScience.IsolatedCenter.Dynamics
import Mathlib.Analysis.ODE.PicardLindelof

namespace Flock

open Set Filter Finset ComplexConjugate
open scoped Topology ContDiff

noncomputable section

def platePair (z : ℂ) : ℝ :=
  sigma (Real.sqrt (1+z.re^2+z.im^2)-1-sigma 1)

theorem norm_sq_coords (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem platePair_eq (z : ℂ) : platePair z=sigma (sigma ‖z‖ -sigma 1) := by
  change sigma (Real.sqrt (1+z.re^2+z.im^2)-1-sigma 1) =
    sigma (Real.sqrt (1+‖z‖^2)-1-sigma 1)
  rw [norm_sq_coords,add_assoc]

theorem sigma_smooth {n : WithTop ℕ∞} : ContDiff ℝ n sigma := by
  unfold sigma
  have hs : ContDiff ℝ n (fun z : ℝ=>1+z^2) := by fun_prop
  exact (hs.sqrt (fun _=>by positivity)).sub contDiff_const

theorem platePair_smooth {n : WithTop ℕ∞} : ContDiff ℝ n platePair := by
  have hr : ContDiff ℝ n (fun z : ℂ=>z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ n (fun z : ℂ=>z.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ n (fun z : ℂ=>1+z.re^2+z.im^2) :=
    (contDiff_const.add (hr.pow 2)).add (hi.pow 2)
  exact sigma_smooth.comp (((hs.sqrt (fun _=>by positivity)).sub contDiff_const).sub contDiff_const)

theorem J_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (fun q : Config=>J q) := by
  have h (i : Agent) : ContDiff ℝ n (fun q : Config=>‖q i‖^2) := by
    simp_rw [norm_sq_coords]
    have hr : ContDiff ℝ n (fun q : Config=>(q i).re) := Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    have hi : ContDiff ℝ n (fun q : Config=>(q i).im) := Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    exact (hr.pow 2).add (hi.pow 2)
  unfold J
  exact (ContDiff.sum (fun i _=>h i)).div_const _

theorem split_smooth {n : WithTop ℕ∞} : ContDiff ℝ n shapeOf := by
  have hm : ContDiff ℝ n outerMean := by
    unfold outerMean mean outer
    exact (ContDiff.sum (fun i _=>contDiff_apply ℝ ℂ (some i))).div_const _
  exact contDiff_pi.2 (fun i=>(contDiff_apply ℝ ℂ (some i)).sub hm)

def modelShape (y : Shape) : ℝ :=
  (∑ i : Pt, ∑ j : Pt, if qdiff i j=1 then platePair (side y i j) else 0)/2

theorem modelShape_smooth {n : WithTop ℕ∞} : ContDiff ℝ n modelShape := by
  unfold modelShape
  refine (ContDiff.sum (fun i _=>ContDiff.sum (fun j _=>?_))).div_const _
  split
  · exact platePair_smooth.comp ((contDiff_apply ℝ ℂ j).sub (contDiff_apply ℝ ℂ i))
  · exact contDiff_const

def modelU (lam : ℝ) (q : Config) : ℝ :=
  baseline+modelShape (shapeOf q)+lam*J q

theorem modelU_smooth {n : WithTop ℕ∞} (lam : ℝ) : ContDiff ℝ n (modelU lam) :=
  (contDiff_const.add (modelShape_smooth.comp split_smooth)).add (contDiff_const.mul J_smooth)

theorem modelU_eq (lam : ℝ) {q : Config} (hq : Board q) : modelU lam q=publishedU lam q := by
  have hW : modelShape (shapeOf q)=W (shapeOf q) := by
    unfold modelShape W
    congr 1
    refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>?_))
    unfold activeTerm
    split
    · rw [platePair_eq]
      exact (pair_on_plate (norm_nonneg _) (by linarith [(abs_le.mp (active_len_bounds hq.1 ‹_›)).2])).symm
    · rfl
  have hV : publishedV q=W (shapeOf q)+baseline := by
    simpa only [assemble_split] using V_assemble hq.1 hq.2.1 hq.2.2
  unfold modelU publishedU
  rw [hW,hV]
  ring

def edgeWeight : Agent → Agent → ℝ
  | some i,some j => if qdiff i j=1 then 1 else 0
  | _,_ => 0

theorem edgeWeight_matches {q : Config} (hq : Board q) (i j : Agent) :
    edgeWeight i j=influence q i j := by
  have hdiag (k : Pt) : qdiff k k=0 := by simp [qdiff,qint]
  have houtside {s : ℝ} (hs : cutoff ≤ s) :
      publishedBump (sigma s/sigma cutoff)=0 := by
    rw [published_eq_bump (div_nonneg (sigma_nonneg _) sigma_cutoff_pos.le)]
    exact bump_cut ((le_div_iff₀ sigma_cutoff_pos).mpr (by
      simpa only [one_mul] using sigma_mono (by norm_num [cutoff]) hs))
  have hcenter (k : Pt) : cutoff ≤ ‖q (some k)-q none‖ := by
    have h := board_center_gap hq.1 hq.2.1 hq.2.2 k
    have he : shapeOf q k+outerMean q=q (some k) := congrFun (assemble_split q) (some k)
    rw [he] at h
    exact h.le
  have houter (k l : Pt) : q (some l)-q (some k)=side (shapeOf q) k l := by
    unfold side shapeOf centered outer
    ring
  cases i <;> cases j
  · simp [influence,edgeWeight]
  · simp only [edgeWeight,influence,reduceCtorEq,if_false]
    exact (houtside (hcenter _)).symm
  · simp only [edgeWeight,influence,reduceCtorEq,if_false]
    rw [norm_sub_rev]
    exact (houtside (hcenter _)).symm
  · rename_i i j
    simp only [influence,edgeWeight,Option.some.injEq]
    by_cases h : i=j
    · subst j; simp [hdiag]
    · rw [if_neg h,houter]
      by_cases hu : qdiff i j=1
      · rw [if_pos hu,published_eq_bump (div_nonneg (sigma_nonneg _) sigma_cutoff_pos.le)]
        refine (bump_plate ((div_le_iff₀ sigma_cutoff_pos).mpr (sigma_plate ?_ (norm_nonneg _)))).symm
        have hent := (abs_le.mp (active_len_bounds hq.1 hu)).2
        linarith
      · rw [if_neg hu,houtside ((cutoff_gaps hq.1).2.1 i j h hu).le]

def modelDamping (c₂ : ℝ) (s : State) : Config :=
  fun i => (c₂:ℂ)*s.2 i+∑ j, ((edgeWeight i j):ℂ)*(s.2 i-s.2 j)

theorem modelDamping_matches (c₂ : ℝ) (s : State) (hq : Board s.1) :
    modelDamping c₂ s=damping c₂ s.1 s.2 := by
  funext i
  simp only [modelDamping,damping,edgeWeight_matches hq]

theorem modelDamping_smooth {n : WithTop ℕ∞} (c₂ : ℝ) : ContDiff ℝ n (modelDamping c₂) := by
  apply contDiff_pi.2
  intro i
  have hi (j : Agent) : ContDiff ℝ n (fun s : State =>s.2 j) :=
    (contDiff_apply ℝ ℂ j).comp contDiff_snd
  exact ((contDiff_const.mul (hi i)).add (ContDiff.sum (fun j _=>
    contDiff_const.mul ((hi i).sub (hi j)))))

def reBasis (i : Agent) : Config := Pi.single i 1
def imBasis (i : Agent) : Config := Pi.single i Complex.I

def representative (L : Config →L[ℝ] ℝ) (i : Agent) : ℂ :=
  (L (reBasis i):ℂ)+(L (imBasis i):ℂ)*Complex.I

theorem dot_representative (L : Config →L[ℝ] ℝ) (a : Config) :
    L a=dot (representative L) a := by
  have he : a=∑ i : Agent, ((a i).re • reBasis i+(a i).im • imBasis i) := by
    funext j
    symm
    simp only [sum_apply,Pi.add_apply,Pi.smul_apply,reBasis,imBasis,Pi.single_apply]
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi=>by simp [Ne.symm hi])]
    apply Complex.ext <;> simp
  conv_lhs => rw [he]
  simp only [map_sum,map_add,map_smul,smul_eq_mul,dot,bil,representative]
  refine sum_congr rfl (fun i _=>?_ )
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

def modelGradient (lam : ℝ) (q : Config) : Config := representative (fderiv ℝ (modelU lam) q)

theorem modelGradient_differentiable (lam : ℝ) : ContDiff ℝ 1 (modelGradient lam) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (modelU lam)) :=
    (modelU_smooth (n:=2) lam).fderiv_right (by norm_num)
  refine contDiff_pi.2 (fun i=>?_ )
  have hR := Complex.ofRealCLM.contDiff.comp (hd.clm_apply (contDiff_const (c:=reBasis i)))
  have hI := Complex.ofRealCLM.contDiff.comp (hd.clm_apply (contDiff_const (c:=imBasis i)))
  exact hR.add (hI.mul contDiff_const)

def modelField (lam c₂ : ℝ) (s : State) : State :=
  (s.2,-modelGradient lam s.1-modelDamping c₂ s)

theorem modelField_differentiable (lam c₂ : ℝ) : ContDiff ℝ 1 (modelField lam c₂) :=
  contDiff_snd.prodMk (((modelGradient_differentiable lam).comp contDiff_fst).neg.sub (modelDamping_smooth c₂))

theorem model_initial_flow (lam c₂ : ℝ) {x : State} (hx : BoardInner x.1) :
    ∃ T > (0:ℝ), ∃ s : ℝ→State, s 0=x ∧ StructuralSegment lam c₂ T s := by
  have hmodel : ContDiffAt ℝ 1 (modelField lam c₂) x := (modelField_differentiable lam c₂).contDiffAt
  obtain ⟨s,h₀,r,hr,hs⟩ := hmodel.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hopen : ∀ᶠ t in 𝓝 (0:ℝ), BoardInner (s t).1 := by
    have hzero : (0:ℝ)∈Ioo (0-r) (0+r) := ⟨by linarith,by linarith⟩
    have hd := (hs 0 hzero).continuousAt
    have hn : {q : Config | BoardInner q} ∈ 𝓝 (s 0).1 := by
      rw [h₀]
      exact boardInner_open.mem_nhds hx
    exact hd.fst hn
  obtain ⟨e,he,hes⟩ := Metric.mem_nhds_iff.mp hopen
  let T := min (e/2) (r/2)
  have hT : 0 < T := lt_min (by positivity) (by positivity)
  have hTr : T < r := (min_le_right _ _).trans_lt (by linarith)
  have hTe : T < e := (min_le_left _ _).trans_lt (by linarith)
  have hinterval : Icc (0:ℝ) T ⊆ Ioo (0-r) (0+r) := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨T,hT,s,h₀,?_,?_⟩
  · exact fun t ht=>(hs t (hinterval ht)).continuousAt.continuousWithinAt
  · intro t ht
    have hq : BoardInner (s t).1 := hes (Metric.mem_ball.mpr (by
      rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans hTe))
    have hs' := hs t (hinterval ⟨ht.1.le,ht.2.le⟩)
    let X := (s t).1
    have hEq : modelU lam =ᶠ[𝓝 X] publishedU lam :=
      Filter.mem_of_superset (boardInner_open.mem_nhds hq)
        (fun q hq=>modelU_eq lam (boardInner_board hq))
    have hd := ((modelU_smooth (n:=1) lam).differentiable (by norm_num) X).hasFDerivAt
    have hfd : fderiv ℝ (modelU lam) X=fderiv ℝ (publishedU lam) X := hEq.fderiv_eq
    refine ⟨modelGradient lam X, hfd ▸ (hEq.hasFDerivAt_iff.mp hd),?_,?_,?_⟩
    · intro a
      rw [←hfd]
      exact dot_representative _ _
    · exact (ContinuousLinearMap.fst ℝ Config Config).hasFDerivAt.comp_hasDerivAt t hs'
    · have hV := (ContinuousLinearMap.snd ℝ Config Config).hasFDerivAt.comp_hasDerivAt t hs'
      change HasDerivAt (fun u=>(s u).2) (-modelGradient lam X-modelDamping c₂ (s t)) t at hV
      rw [modelDamping_matches c₂ (s t) (boardInner_board hq)] at hV
      exact hV

#print axioms model_initial_flow

end
end Flock
