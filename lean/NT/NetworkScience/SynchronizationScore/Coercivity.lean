import NT.NetworkScience.SynchronizationScore.Topology
import NT.NetworkScience.SynchronizationScore.Operators
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace DCB
open Finset
open scoped BigOperators
noncomputable section

def vertexSq {V : Type*} [Fintype V] (q : V→ℝ) : ℝ := ∑ v,(q v)^2

def edgeSq {V E : Type*} [Fintype E] (tail head : E→V) (q : V→ℝ) : ℝ :=
  ∑ e,(drop tail head q e)^2

theorem vertexSq_nonneg {V : Type*} [Fintype V] (z : V→ℝ) : 0≤vertexSq z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem edgeSq_nonneg {V E : Type*} [Fintype E] (ta he : E→V) (z : V→ℝ) :
    0≤edgeSq ta he z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vertexSq_pos {V : Type*} [Fintype V] {z : V→ℝ} (h : z≠0) :
    0<vertexSq z := by
  refine lt_of_le_of_ne (vertexSq_nonneg z) ?_
  intro hh
  apply h
  funext j
  change z j=0
  have hle : (z j)^2≤vertexSq z :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith only [hle,hh,sq_nonneg (z j)]

theorem vertexSq_smul {V : Type*} [Fintype V] (c : ℝ) (z : V→ℝ) :
    vertexSq (c•z)=c^2*vertexSq z := by
  simp only [vertexSq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem edgeSq_smul {V E : Type*} [Fintype E] (tail head : E→V) (c : ℝ) (z : V→ℝ) :
    edgeSq tail head (c•z)=c^2*edgeSq tail head z := by
  simp only [edgeSq,drop,Pi.smul_apply,smul_eq_mul,←mul_sub,mul_pow,Finset.mul_sum]

theorem drop_zero_constant {h k : ℕ} (z : Vertex h k→ℝ)
    (hz : ∀ e : Arc h k,drop tail head z e=0) : ∀ v w,z v=z w := by
  have hconn:=network_connected h k
  intro v w
  obtain ⟨walk⟩ := hconn.preconnected v w
  induction walk with
  | nil => rfl
  | cons ha _ ih =>
    obtain ⟨e,he|he⟩ := ha
    · have he' := hz e
      have hh := sub_eq_zero.mp he'
      rw [he.1,he.2] at hh
      exact hh.trans ih
    · have he' := hz e
      have hh := sub_eq_zero.mp he'
      rw [he.1,he.2] at hh
      exact hh.symm.trans ih

variable {V E : Type*} [Fintype V] [Fintype E]

private theorem edgeSq_pos (ta he : E→V)
    (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w)
    (z : V→ℝ) (hz : ∑ i,z i=0) (hne : z≠0) :
    0<edgeSq ta he z := by
  refine lt_of_le_of_ne (edgeSq_nonneg ta he z) ?_
  intro h0
  have hdrop (e : E) : drop ta he z e=0 := by
    have hh : (drop ta he z e)^2≤edgeSq ta he z :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ e)
    nlinarith only [hh,h0,sq_nonneg (drop ta he z e)]
  apply hne
  funext i
  change z i=0
  have hsum : (∑ j,z j)=∑ _ : V,z i :=
    Finset.sum_congr rfl (fun j _ => hconn z hdrop j i)
  rw [hz] at hsum
  have hr : (Fintype.card V:ℝ)*z i=0 := by simpa using hsum.symm
  haveI : Nonempty V := ⟨i⟩
  have hv : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact (mul_eq_zero.mp hr).resolve_left hv.ne'

/-- Strict positivity on the zero-sum sphere gives a uniform
coercivity constant. Compactness is for the actual finite product. -/
theorem coercivity (ta he : E→V)
    (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w) :
    ∃ m : ℝ, 0<m ∧ ∀ z : V→ℝ,(∑ i,z i)=0 → m*vertexSq z≤edgeSq ta he z := by
  let S : Set (V→ℝ) := {z | (∑ i,z i)=0 ∧ vertexSq z=1}
  let C : Set (V→ℝ) := Set.pi Set.univ fun _ => Set.Icc (-1:ℝ) 1
  have hs : IsClosed S := by
    have hsum : Continuous (fun z : V→ℝ => ∑ i,z i) := by fun_prop
    have hsq : Continuous (vertexSq : (V→ℝ)→ℝ) := by unfold vertexSq; fun_prop
    exact (isClosed_eq hsum continuous_const).inter (isClosed_eq hsq continuous_const)
  have hc : IsCompact C := isCompact_univ_pi fun _=>isCompact_Icc
  have hSC : S⊆C := by
    intro z hz i _
    have hi : (z i)^2≤vertexSq z :=
      Finset.single_le_sum (f:=fun j => (z j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h' : (z i)^2≤(1:ℝ)^2 := by
      have he : vertexSq z=1 := hz.2
      rw [he] at hi
      simpa using hi
    exact abs_le.mp (abs_le_of_sq_le_sq h' (by norm_num))
  have hk : IsCompact S := hc.of_isClosed_subset hs hSC
  have hcont : Continuous (edgeSq ta he : (V→ℝ)→ℝ) := by unfold edgeSq drop; fun_prop
  have scaling (z : V→ℝ) (hz : (∑ i,z i)=0) (hne : z≠0) :
      ∃ a : ℝ, 0<a ∧ (a•z)∈S ∧ a^2*vertexSq z=1 := by
    have hpos := vertexSq_pos hne
    let a := (Real.sqrt (vertexSq z))⁻¹
    have ha : 0<a := inv_pos.mpr (Real.sqrt_pos.2 hpos)
    have hid : a^2*vertexSq z=1 := by
      have hsq := Real.sq_sqrt hpos.le
      rw [←hsq]
      dsimp [a]
      rw [←mul_pow,inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne',one_pow]
    refine ⟨a,ha,⟨?_,?_⟩,hid⟩
    · simp [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,hz]
    · rw [vertexSq_smul,hid]
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn hne hcont.continuousOn
    have hn : p≠0 := by
      intro hh
      have he := hp.2
      simp [hh,vertexSq] at he
    let m := edgeSq ta he p
    have hm : 0<m := edgeSq_pos ta he hconn p hp.1 hn
    refine ⟨m,hm,fun z hz => ?_⟩
    by_cases hzero : z=0
    · simp [hzero,vertexSq,edgeSq,drop]
    obtain ⟨c,hc,hcS,hc_sq⟩ := scaling z hz hzero
    have hh : m≤edgeSq ta he (c•z) := hmin hcS
    rw [edgeSq_smul] at hh
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
    calc
      c^2*(m*vertexSq z)=m*(c^2*vertexSq z) := by ring
      _ = m := by rw [hc_sq,mul_one]
      _ ≤ _ := hh
  · refine ⟨1,one_pos,fun z hz => ?_⟩
    by_cases hzero : z=0
    · simp [hzero,vertexSq,edgeSq,drop]
    obtain ⟨c,_,hc,_⟩ := scaling z hz hzero
    exact (hne ⟨_,hc⟩).elim

theorem network_coercivity (h k : ℕ) :
    ∃ m : ℝ, 0<m ∧ ∀ z : Vertex h k→ℝ,(∑ i,z i)=0 →
      m*vertexSq z≤edgeSq (tail : Arc h k→_) head z :=
  coercivity _ _ (fun _ => drop_zero_constant _)

#print axioms network_coercivity

end
end DCB
