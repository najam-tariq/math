import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

namespace BJR
open Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 700000

abbrev TypeIndex := Option ℕ
abbrev Vector := TypeIndex→ℝ

def leafMass (i : ℕ) : ℝ := (1/2:ℝ)^(i+2)
def bridge (i : ℕ) : ℝ := (1/2:ℝ)^(4*i+12)
def feedback (i : ℕ) : ℝ := 2*leafMass i*bridge i

def mass : TypeIndex→ℝ
  | none => 1/2
  | some i => leafMass i

def kernel : TypeIndex→TypeIndex→ℝ
  | none, none => 16
  | some i, none => 2*bridge i
  | none, some i => 2*bridge i
  | some i, some j => if i=j then (leafMass i)⁻¹ else 0

theorem leafMass_pos (i : ℕ) : 0<leafMass i := pow_pos (by norm_num) _
theorem bridge_pos (i : ℕ) : 0<bridge i := pow_pos (by norm_num) _
theorem feedback_pos (i : ℕ) : 0<feedback i :=
  mul_pos (mul_pos (by norm_num) (leafMass_pos i)) (bridge_pos i)

theorem bridge_small (i : ℕ) : bridge i≤1/256 := by
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    (show 8≤4*i+12 by omega)).trans_eq (by norm_num)

theorem root_bridge (i : ℕ) : Real.sqrt (bridge i)=(1/2:ℝ)^(2*i+6) := by
  have h : bridge i=((1/2:ℝ)^(2*i+6))^2 := by
    unfold bridge
    rw [←pow_mul]
    congr 1
    omega
  rw [h,Real.sqrt_sq (by positivity)]

theorem leaf_summable : Summable leafMass := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  unfold leafMass
  simp_rw [pow_add]
  exact h.mul_right _

theorem leaf_sum : ∑' i, leafMass i=1/2 := by
  unfold leafMass
  simp_rw [pow_add]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)]
  norm_num

theorem feedback_bdd (i : ℕ) : feedback i≤leafMass i/128 := by
  unfold feedback
  have h := mul_le_mul_of_nonneg_left (bridge_small i)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (leafMass_pos i).le)
  linarith only [h]

theorem feedback_summable : Summable feedback :=
  Summable.of_nonneg_of_le (fun i=>(feedback_pos i).le) feedback_bdd (leaf_summable.div_const _)

theorem feedback_sum_bdd : ∑' i, feedback i≤1/256 := by
  have h := feedback_summable.tsum_le_tsum feedback_bdd (leaf_summable.div_const 128)
  rw [tsum_div_const,leaf_sum] at h
  exact h.trans_eq (by norm_num)

theorem feedback_div_root_summable : Summable (fun i=>feedback i/Real.sqrt (bridge i)) := by
  have hh (i : ℕ) : feedback i/Real.sqrt (bridge i)=2*leafMass i*Real.sqrt (bridge i) := by
    have h := bridge_pos i
    unfold feedback
    field_simp [Real.sqrt_ne_zero'.mpr h]
    rw [Real.sq_sqrt h.le]
  simp_rw [hh]
  refine Summable.of_nonneg_of_le (fun i=>mul_nonneg (mul_nonneg (by norm_num) (leafMass_pos i).le) (Real.sqrt_nonneg _) ) ?_
    (leaf_summable.mul_left 2)
  intro i
  have hr : Real.sqrt (bridge i)≤1 :=
    (Real.sqrt_le_iff).mpr ⟨zero_le_one,by linarith [bridge_small i]⟩
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (leafMass_pos i).le) hr

theorem mass_pos (s : TypeIndex) : 0<mass s := by
  cases s
  · norm_num [mass]
  · exact leafMass_pos _

theorem summable_option (f : TypeIndex → ℝ) : Summable f ↔ Summable (fun i : ℕ => f (some i)) := by
  refine ⟨fun hf => hf.comp_injective (Option.some_injective ℕ), ?_⟩
  intro hf
  let e : ℕ ⊕ PUnit.{1} ≃ TypeIndex := (Equiv.optionEquivSumPUnit ℕ).symm
  apply (e.summable_iff (f := f)).mp
  have hu : HasSum (fun _ : PUnit.{1} => f none) (f none) := by simp
  exact Summable.sum (f ∘ e) hf hu.summable

theorem tsum_option {f : TypeIndex → ℝ} (hf : Summable f) :
    (∑' s, f s) = f none + ∑' i : ℕ, f (some i) := by
  let e : ℕ ⊕ PUnit.{1} ≃ TypeIndex := (Equiv.optionEquivSumPUnit ℕ).symm
  have h₁ : Summable (fun i : ℕ => f (some i)) := (summable_option f).mp hf
  have h₂ : HasSum (fun _ : PUnit.{1} => f none) (f none) := by simp
  have h := HasSum.sum (f := f ∘ e) h₁.hasSum h₂
  exact e.tsum_eq (f := f) ▸ (h.tsum_eq.trans (add_comm _ _))

theorem mass_summable : Summable mass := by
  rw [summable_option]
  exact leaf_summable

theorem mass_sum : ∑' i, mass i=1 := by
  rw [tsum_option mass_summable]
  change 1/2+(∑' i,leafMass i)=1
  rw [leaf_sum]
  norm_num

theorem kernel_nonneg (s t : TypeIndex) : 0≤kernel s t := by
  cases s <;> cases t <;> simp only [kernel]
  · norm_num
  · exact mul_nonneg (by norm_num) (bridge_pos _).le
  · exact mul_nonneg (by norm_num) (bridge_pos _).le
  · split
    · exact inv_nonneg.mpr (leafMass_pos _).le
    · exact le_rfl

theorem kernel_symmetric (s t : TypeIndex) : kernel s t=kernel t s := by
  cases s <;> cases t <;> simp only [kernel]
  rename_i i j
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem kernel_hub_pos (s : TypeIndex) : 0<kernel s none := by
  cases s
  · norm_num [kernel]
  · exact mul_pos (by norm_num) (bridge_pos _)

/-- A cut with both sides nonempty cannot have every crossing kernel
entry zero: otherwise both sides would have to contain the hub. -/
theorem irreducible (A : Set TypeIndex) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ s∈A, ∃ t∉A, 0<kernel s t := by
  by_cases h : none∈A
  · obtain ⟨t,ht⟩ := hAc
    exact ⟨none,h,t,ht,by rw [kernel_symmetric]; exact kernel_hub_pos t⟩
  · obtain ⟨s,hs⟩ := hA
    exact ⟨s,hs,none,h,kernel_hub_pos s⟩

theorem weighted_row_hub :
    (fun t=>kernel none t*mass t)=(fun (t : TypeIndex) => match t with
      | none => 8
      | some i => feedback i) := by
  funext t
  cases t
  · norm_num [kernel,mass]
  · simp only [kernel,mass,feedback]; ring

theorem weighted_row_leaf (i : ℕ) :
    (fun t=>kernel (some i) t*mass t)=(fun (t : TypeIndex) => match t with
      | none => bridge i
      | some j => if j=i then 1 else 0) := by
  funext t
  cases t
  · simp [kernel,mass]; ring
  · rename_i j
    by_cases h : j=i
    · subst j; simp [kernel,mass,(leafMass_pos i).ne']
    · simp [kernel,mass,h,Ne.symm h]

theorem row_summable (s : TypeIndex) : Summable (fun t=>kernel s t*mass t) := by
  cases s
  · rw [weighted_row_hub,summable_option]
    exact feedback_summable
  · rw [weighted_row_leaf,summable_option]
    exact (hasSum_ite_eq _ _).summable

theorem row_sum_hub :
    (∑' t, kernel none t*mass t)=8+∑' i,feedback i := by
  rw [tsum_option (row_summable none)]
  rw [congrFun weighted_row_hub none]
  simp_rw [congrFun weighted_row_hub (some _)]

theorem row_sum_leaf (i : ℕ) :
    (∑' t, kernel (some i) t*mass t)=1+bridge i := by
  rw [tsum_option (row_summable (some i))]
  rw [congrFun (weighted_row_leaf i) none]
  simp_rw [congrFun (weighted_row_leaf i) (some _)]
  change bridge i+(∑' j : ℕ, if j=i then (1:ℝ) else 0)=1+bridge i
  rw [(hasSum_ite_eq _ _).tsum_eq,add_comm]

theorem row_sum_bdd (s : TypeIndex) :
    (∑' t, kernel s t*mass t)≤9 := by
  cases s
  · rw [row_sum_hub]; linarith [feedback_sum_bdd]
  · rw [row_sum_leaf]; linarith [bridge_small ‹ℕ›]

set_option maxHeartbeats 3000000 in
theorem pair_summable : Summable (fun p : TypeIndex×TypeIndex=>mass p.1*(kernel p.1 p.2*mass p.2)) := by
  let F : TypeIndex × TypeIndex → ℝ := fun p => mass p.1 * (kernel p.1 p.2 * mass p.2)
  have hp : 0 ≤ F := fun p =>
    mul_nonneg (mass_pos p.1).le (mul_nonneg (kernel_nonneg p.1 p.2) (mass_pos p.2).le)
  change Summable F
  apply (summable_prod_of_nonneg hp).mpr
  refine ⟨?_, ?_⟩
  · intro s
    exact (row_summable s).mul_left (mass s)
  · have he (s : TypeIndex) : (∑' t, F (s,t)) =
        mass s*(∑' t, kernel s t*mass t) := by
      change (∑' t, mass s*(kernel s t*mass t)) = _
      rw [tsum_mul_left]
    simp_rw [he]
    have hn (s : TypeIndex) : 0 ≤ mass s * (∑' t, kernel s t * mass t) :=
      mul_nonneg (mass_pos s).le (tsum_nonneg (fun t : TypeIndex =>
        mul_nonneg (kernel_nonneg s t) (mass_pos t).le))
    have hb (s : TypeIndex) : mass s * (∑' t, kernel s t * mass t) ≤ mass s * 9 :=
      mul_le_mul_of_nonneg_left (row_sum_bdd s) (mass_pos s).le
    have hs : Summable (fun s : TypeIndex => mass s * 9) := mass_summable.mul_right (9:ℝ)
    exact Summable.of_nonneg_of_le hn hb hs

theorem square_row_unbounded : ¬ ∃ C : ℝ, ∀ s, (∑' t, (kernel s t)^2*mass t)≤C := by
  rintro ⟨C,hC⟩
  obtain ⟨i,hi⟩ := exists_nat_gt C
  have hs : Summable (fun t=>kernel (some i) t ^2 * mass t) := by
    rw [summable_option]
    have he (j : ℕ) : kernel (some i) (some j)^2*mass (some j) =
        if j=i then (leafMass i)⁻¹ else 0 := by
      by_cases h : j=i
      · subst j
        simp only [kernel,mass,if_true]
        field_simp [(leafMass_pos i).ne']
      · simp [kernel,h,Ne.symm h]
    simp_rw [he]
    exact (hasSum_ite_eq _ _).summable
  have ha := hs.le_tsum (some i) (fun _ _=>mul_nonneg (sq_nonneg _) (mass_pos _).le)
  have hId : kernel (some i) (some i)^2*mass (some i)=(leafMass i)⁻¹ := by
    simp only [kernel,mass,if_true]
    field_simp [(leafMass_pos i).ne']
  rw [hId] at ha
  have hVal : (leafMass i)⁻¹=(2:ℝ)^(i+2) := by
    unfold leafMass
    rw [← inv_pow]; norm_num
  rw [hVal] at ha
  have hb : (i:ℝ)≤(2:ℝ)^(i+2) := by
    have hn : i+2≤2^(i+2) := Nat.le_of_lt Nat.lt_two_pow_self
    have hh : (i+2:ℝ)≤(2:ℝ) ^(i+2) := by exact_mod_cast hn
    linarith
  linarith only [hb,ha,hC (some i),hi]

#print axioms pair_summable
#print axioms square_row_unbounded
end
end BJR
