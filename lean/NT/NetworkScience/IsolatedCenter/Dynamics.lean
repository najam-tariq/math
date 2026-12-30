import NT.NetworkScience.IsolatedCenter.Result
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic

namespace Flock

open Set Finset ComplexConjugate
open scoped Topology

noncomputable section

def bil (a b : ℂ) : ℝ := (conj a*b).re

theorem bil_comm (a b : ℂ) : bil a b=bil b a := by
  unfold bil
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem bil_self (a : ℂ) : bil a a=‖a‖^2 := by
  rw [bil,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem bil_add (a b c : ℂ) : bil a (b+c)=bil a b+bil a c := by
  simp [bil,mul_add,Complex.add_re]

theorem bil_sub (a b c : ℂ) : bil a (b-c)=bil a b-bil a c := by
  simp [bil,mul_sub,Complex.sub_re]

theorem bil_mul (a b : ℂ) (r : ℝ) : bil a ((r:ℂ)*b)=r*bil a b := by
  rw [bil,bil,show conj a*((r:ℂ)*b)=(r:ℂ)*(conj a*b) by ring,Complex.mul_re]
  simp

theorem bil_sum {ι : Type*} (a : ℂ) (s : Finset ι) (b : ι→ℂ) :
    bil a (∑ i ∈ s, b i)=∑ i ∈ s, bil a (b i) := by
  simp only [bil,mul_sum,Complex.re_sum]

def dot (v a : Config) : ℝ := ∑ i, bil (v i) (a i)

theorem dot_comm (v a : Config) : dot v a=dot a v := by simp only [dot]; exact sum_congr rfl (fun _ _=>bil_comm _ _)

theorem dot_add (v a b : Config) : dot v (a+b)=dot v a+dot v b := by
  simp only [dot,Pi.add_apply,bil_add,sum_add_distrib]

theorem dot_neg (v a : Config) : dot v (-a)= -dot v a := by
  simp only [dot,Pi.neg_apply,bil,mul_neg,Complex.neg_re,sum_neg_distrib]

theorem dot_sub (v a b : Config) : dot v (a-b)=dot v a-dot v b := by
  simp only [dot,Pi.sub_apply,bil_sub,sum_sub_distrib]

/-- Eq. (11) for the nonnegative sigma distances, with zero diagonal. -/
def influence (q : Config) (i j : Agent) : ℝ :=
  if i=j then 0 else publishedBump (sigma ‖q j-q i‖/sigma cutoff)

theorem influence_nonneg (q : Config) (i j : Agent) : 0 ≤ influence q i j := by
  unfold influence
  split
  · exact le_rfl
  · rw [published_eq_bump (div_nonneg (sigma_nonneg _) sigma_cutoff_pos.le)]
    exact bump_nonneg _

theorem influence_symm (q : Config) (i j : Agent) : influence q i j=influence q j i := by
  unfold influence
  rw [norm_sub_rev]
  simp [eq_comm]

/-- Block Laplacian plus c₂ times the identity, as in Eq. (34). -/
def damping (c₂ : ℝ) (q v : Config) : Config :=
  fun i => (c₂:ℂ)*v i+∑ j, ((influence q i j):ℂ)*(v i-v j)

theorem damping_nonneg {c₂ : ℝ} (h₂ : 0 ≤ c₂) (q v : Config) :
    0 ≤ dot v (damping c₂ q v) := by
  let term (i j : Agent) := influence q i j*bil (v i) (v i-v j)
  have he (i j : Agent) : term i j+term j i=influence q i j*‖v i-v j‖^2 := by
    rw [show term i j=influence q i j*bil (v i) (v i-v j) from rfl,
      show term j i=influence q j i*bil (v j) (v j-v i) from rfl,
      influence_symm q j i,←bil_self (v i-v j)]
    simp only [bil_sub]
    rw [bil_comm (v i-v j) (v i),bil_comm (v i-v j) (v j)]
    simp only [bil_sub]
    ring
  have hn : 0 ≤ ∑ i : Agent, ∑ j : Agent, (term i j+term j i) := by
    refine sum_nonneg (fun i _=>sum_nonneg (fun j _=>?_))
    rw [he]
    exact mul_nonneg (influence_nonneg _ _ _) (sq_nonneg _)
  have hs : 0 ≤ ∑ i : Agent, ∑ j : Agent, term i j := by
    simp only [sum_add_distrib] at hn
    rw [Finset.sum_comm (f:=fun i j=>term j i)] at hn
    linarith
  have hdot : dot v (damping c₂ q v)=
      (∑ i : Agent, c₂*‖v i‖^2)+(∑ i : Agent, ∑ j : Agent, term i j) := by
    simp only [dot,damping,bil_add,bil_mul,bil_self,bil_sum,sum_add_distrib,term]
  rw [hdot]
  exact add_nonneg (sum_nonneg (fun _ _=>mul_nonneg h₂ (sq_nonneg _))) hs

theorem hasDerivAt_sqNorm {f : ℝ→ℂ} {g : ℂ} {t : ℝ} (hf : HasDerivAt f g t) :
    HasDerivAt (fun s=>‖f s‖^2) (2*bil (f t) g) t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hd := (hr.pow 2).add (hi.pow 2)
  have he (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  simp only [he]
  convert hd using 1
  simp only [bil,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
  ring

theorem hasDerivAt_J {v : ℝ→Config} {a : Config} {t : ℝ} (hv : HasDerivAt v a t) :
    HasDerivAt (fun s=>J (v s)) (dot (v t) a) t := by
  have hi (i : Agent) : HasDerivAt (fun s=>v s i) (a i) t := by
    let L : Config →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact L.hasFDerivAt.comp_hasDerivAt t hv
  have h := (HasDerivAt.sum (u:=Finset.univ) (fun (i : Agent) _=>hasDerivAt_sqNorm (hi i))).div_const 2
  unfold J dot
  convert h using 1
  rw [←Finset.mul_sum]
  ring

def Hamiltonian (lam : ℝ) (s : State) : ℝ := publishedU lam s.1+J s.2

theorem H_cont (lam : ℝ) : Continuous (Hamiltonian lam) :=
  ((U_cont lam).comp continuous_fst).add (J_cont.comp continuous_snd)

/-- Eq. (34) on positive times. The gradient is the Euclidean representative
of the Fréchet derivative under the real coordinate pairing. A continuous
path on the real line may be extended constantly before time zero. -/
def StructuralAt (lam c₂ : ℝ) (s : ℝ→State) (t : ℝ) : Prop :=
  ∃ g : Config,
    HasFDerivAt (publishedU lam) (fderiv ℝ (publishedU lam) (s t).1) (s t).1 ∧
    (∀ a, fderiv ℝ (publishedU lam) (s t).1 a=dot g a) ∧
    HasDerivAt (fun u=> (s u).1) (s t).2 t ∧
    HasDerivAt (fun u=> (s u).2) (-g-damping c₂ (s t).1 (s t).2) t

def StructuralSolution (lam c₂ : ℝ) (s : ℝ→State) : Prop :=
  Continuous s ∧ ∀ t, 0 < t → StructuralAt lam c₂ s t

def StructuralSegment (lam c₂ T : ℝ) (s : ℝ→State) : Prop :=
  ContinuousOn s (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, StructuralAt lam c₂ s t

theorem structural_energy_deriv {lam c₂ : ℝ} {s : ℝ→State} {t : ℝ}
    (h : StructuralAt lam c₂ s t) :
    HasDerivAt (fun u=>Hamiltonian lam (s u)) (-dot (s t).2 (damping c₂ (s t).1 (s t).2)) t := by
  obtain ⟨g,hU,hd,hx,hv⟩ := h
  have hU' := hU.comp_hasDerivAt t hx
  have hJ := hasDerivAt_J hv
  have he := hU'.add hJ
  rw [hd,dot_sub,dot_neg] at he
  rw [dot_comm g (s t).2] at he
  convert he using 1
  ring

theorem structural_energy_antitone {lam c₂ : ℝ} (h₂ : 0 ≤ c₂) {s : ℝ→State}
    (hs : StructuralSolution lam c₂ s) :
    AntitoneOn (fun t=>Hamiltonian lam (s t)) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) ((H_cont lam).comp hs.1).continuousOn
  · rw [interior_Ici]
    exact fun t ht=>(structural_energy_deriv (hs.2 t ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    change deriv (fun u=>Hamiltonian lam (s u)) t ≤ 0
    rw [(structural_energy_deriv (hs.2 t ht)).deriv]
    exact neg_nonpos.mpr (damping_nonneg h₂ _ _)

theorem structural_segment_energy_antitone {lam c₂ T : ℝ} (h₂ : 0 ≤ c₂) {s : ℝ→State}
    (hs : StructuralSegment lam c₂ T s) :
    AntitoneOn (fun t=>Hamiltonian lam (s t)) (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ((H_cont lam).comp_continuousOn hs.1)
  · rw [interior_Icc]
    exact fun t ht=>(structural_energy_deriv (hs.2 t ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    change deriv (fun u=>Hamiltonian lam (s u)) t ≤ 0
    rw [(structural_energy_deriv (hs.2 t ht)).deriv]
    exact neg_nonpos.mpr (damping_nonneg h₂ _ _)

#print axioms damping_nonneg
#print axioms structural_energy_antitone
end
end Flock
