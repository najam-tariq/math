import NT.DynamicalSystems.AutonomousAttractor.ClockDenominators
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace AutonomousStrange

open Filter Set
open scoped Topology
noncomputable section

namespace ClockDenominators

/-- The two error bounds in the clock data already force irrationality. -/
theorem irrational (d : ClockDenominators) : Irrational d.beta := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  obtain ⟨j, hj⟩ := (d.q_atTop.eventually_gt_atTop |(b:ℝ)|).exists
  have hj' : |(b:ℝ)| < (d.q (j+1):ℝ) :=
    hj.trans (by exact_mod_cast d.strict (Nat.lt_succ_self j))
  have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hz : (d.q j:ℝ)*(a:ℝ)-(d.p j:ℝ)*(b:ℝ) =
      (b:ℝ)*((d.q j:ℝ)*d.beta-d.p j) := by
    rw [he]
    field_simp
  have hpos : 0 < |(d.q j:ℝ)*d.beta-d.p j| :=
    lt_of_lt_of_le (by
      have h : (0:ℝ)<d.q j := by exact_mod_cast d.pos j
      positivity) (d.lower j)
  let z : ℤ := (d.q j:ℤ)*a-d.p j*b
  have hzR : (z:ℝ) = (b:ℝ)*((d.q j:ℝ)*d.beta-d.p j) := by
    push_cast [z]
    exact hz
  have hzn : z ≠ 0 := by
    intro h
    have : (0:ℝ) = (b:ℝ)*((d.q j:ℝ)*d.beta-d.p j) := by simpa [h] using hzR
    exact (mul_ne_zero hbR (abs_pos.mp hpos)) this.symm
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hzn
  rw [hzR,abs_mul] at hz1
  have hx : (0:ℝ)<d.q (j+1) := by exact_mod_cast d.pos (j+1)
  have hlt : |(b:ℝ)| *((d.q (j+1):ℝ))⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one hx]
    exact hj'
  exact (not_lt_of_ge hz1) ((mul_le_mul_of_nonneg_left (d.upper j) (abs_nonneg _)).trans_lt hlt)

end ClockDenominators

namespace ClockConvergents

/-- Each digit is one of the two adjacent choices in the manuscript. -/
def digit (bits : ℕ → Bool) (j q : ℕ) : ℕ :=
  ⌈Real.exp ((q:ℝ)^2)⌉₊ + if bits j then 1 else 0

theorem digit_bound (bits : ℕ → Bool) (j q : ℕ) :
    Real.exp ((q:ℝ)^2) ≤ digit bits j q := by
  refine (Nat.le_ceil _).trans ?_
  have h : ⌈Real.exp ((q:ℝ)^2)⌉₊ ≤ digit bits j q := by
    unfold digit
    omega
  exact_mod_cast h

theorem digit_pos (bits : ℕ → Bool) (j q : ℕ) : 0 < digit bits j q := by
  exact_mod_cast (Real.exp_pos _).trans_le (digit_bound bits j q)

/-- The two consecutive numerator/denominator pairs. State zero is
0/1 and 1/(initial+2); the clock starts with the second denominator. -/
def state (initial : ℕ) (bits : ℕ→Bool) : ℕ → (ℤ×ℕ) × (ℤ×ℕ)
  | 0 => ((0,1),(1,initial+2))
  | j+1 => let v := state initial bits j
           let a := digit bits j v.2.2
           (v.2,(a*v.2.1+v.1.1,a*v.2.2+v.1.2))

variable (initial : ℕ) (bits : ℕ→Bool)

def p (n : ℕ) : ℤ := (state initial bits n).1.1
def q (n : ℕ) : ℕ := (state initial bits n).1.2

theorem step (n : ℕ) :
    let a := digit bits n (q initial bits (n+1))
    p initial bits (n+2) = a*p initial bits (n+1)+p initial bits n ∧
    q initial bits (n+2) = a*q initial bits (n+1)+q initial bits n := by
  exact ⟨rfl,rfl⟩

theorem q_pos_and_next (n : ℕ) : 0 < q initial bits n ∧ q initial bits n < q initial bits (n+1) := by
  induction n with
  | zero => change 0 < 1 ∧ 1 < initial+2; omega
  | succ n ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [(step initial bits n).2]
    have ha := digit_pos bits n (q initial bits (n+1))
    change q initial bits (n+1) <
      digit bits n (q initial bits (n+1))*q initial bits (n+1)+q initial bits n
    have hz := Nat.mul_le_mul_right (q initial bits (n+1)) (show 1≤digit bits n _ from ha)
    simp only [one_mul] at hz
    omega

theorem q_pos (n : ℕ) : (0:ℝ) < q initial bits n := by
  exact_mod_cast (q_pos_and_next initial bits n).1

theorem q_growth_strict (n : ℕ) :
    Real.exp (((q initial bits (n+1):ℕ):ℝ)^2) < (q initial bits (n+2):ℝ) := by
  refine (digit_bound bits n (q initial bits (n+1))).trans_lt ?_
  have hs : digit bits n (q initial bits (n+1)) < q initial bits (n+2) := by
    rw [(step initial bits n).2]
    refine (Nat.le_mul_of_pos_right _ (q_pos_and_next initial bits (n+1)).1).trans_lt ?_
    exact Nat.lt_add_of_pos_right (q_pos_and_next initial bits n).1
  exact_mod_cast hs

theorem det_abs (n : ℕ) :
    |(p initial bits (n+1):ℝ)*q initial bits n-(p initial bits n:ℝ)*q initial bits (n+1)|=1 := by
  induction n with
  | zero => norm_num [p,q,state]
  | succ n ih =>
    rw [(step initial bits n).1,(step initial bits n).2]
    push_cast
    convert ih using 1
    rw [← abs_neg]
    congr 1
    ring

/-- The endpoint of the continued-fraction cylinder at stage n. -/
def ratio (n : ℕ) : ℝ := (p initial bits n:ℝ)/(q initial bits n:ℝ)

theorem ratio_gap (n : ℕ) : |ratio initial bits (n+1)-ratio initial bits n| =
    ((q initial bits n:ℝ)*(q initial bits (n+1):ℝ))⁻¹ := by
  unfold ratio
  have h := q_pos initial bits n
  have h' := q_pos initial bits (n+1)
  rw [div_sub_div _ _ h'.ne' h.ne', abs_div,
    mul_comm (q initial bits (n+1):ℝ) (p initial bits n:ℝ), det_abs,
    abs_of_pos (mul_pos h' h), one_div, mul_comm]

/-- The next rational is the weighted mediant and lies between the last two. -/
theorem ratio_between (n : ℕ) : ratio initial bits (n+2) ∈
    uIcc (ratio initial bits n) (ratio initial bits (n+1)) := by
  let a : ℝ := digit bits n (q initial bits (n+1))
  let V : ℝ := q initial bits n
  let W : ℝ := a*q initial bits (n+1)
  have hV : 0<V := q_pos initial bits n
  have ha : 0<a := by
    unfold a
    exact_mod_cast digit_pos bits n (q initial bits (n+1))
  have hW : 0<W := mul_pos ha (q_pos initial bits (n+1))
  have hVW : 0<V+W := add_pos hV hW
  have hr : ratio initial bits (n+2) =
      (V*ratio initial bits n+W*ratio initial bits (n+1))/(V+W) := by
    unfold ratio
    rw [(step initial bits n).1,(step initial bits n).2]
    have hq := q_pos initial bits n
    have hq' := q_pos initial bits (n+1)
    push_cast
    simp only [V,W,a]
    field_simp
    ring
  rw [hr]
  refine ⟨(le_div_iff₀ hVW).mpr ?_, (div_le_iff₀ hVW).mpr ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (ratio initial bits n) (ratio initial bits (n+1))) hV.le,
      mul_le_mul_of_nonneg_left (min_le_right (ratio initial bits n) (ratio initial bits (n+1))) hW.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (ratio initial bits n) (ratio initial bits (n+1))) hV.le,
      mul_le_mul_of_nonneg_left (le_max_right (ratio initial bits n) (ratio initial bits (n+1))) hW.le]

def intervals (n : ℕ) : Set ℝ :=
  uIcc (ratio initial bits n) (ratio initial bits (n+1))

theorem intervals_antitone : Antitone (intervals initial bits) := by
  apply antitone_nat_of_succ_le
  intro n
  exact uIcc_subset_uIcc (right_mem_uIcc) (ratio_between initial bits n)

theorem intervals_nonempty : (⋂ n, intervals initial bits n).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro i
    exact intervals_antitone initial bits (Nat.le_succ i)
  · intro n
    exact ⟨_,left_mem_uIcc⟩
  · exact isCompact_Icc
  · intro n
    exact isClosed_Icc

/-- The finite-cylinder bounds reproduce the continued-fraction winding errors
used by the roof. The lower bound uses one more interval on the far side. -/
theorem interval_winding_bounds {β : ℝ} (hβ : ∀ n, β ∈ intervals initial bits n) (n : ℕ) :
    ((q initial bits n:ℝ)+(q initial bits (n+1):ℝ))⁻¹ ≤
      |(q initial bits n:ℝ)*β-p initial bits n| ∧
    |(q initial bits n:ℝ)*β-p initial bits n| ≤ ((q initial bits (n+1):ℝ))⁻¹ := by
  let A : ℝ := q initial bits n
  let B : ℝ := q initial bits (n+1)
  let C : ℝ := q initial bits (n+2)
  have hA : 0<A := q_pos initial bits n
  have hB : 0<B := q_pos initial bits (n+1)
  have hC : 0<C := q_pos initial bits (n+2)
  have hAB : 0 < A+B := add_pos hA hB
  have hsum : A+B≤C := by
    have hx : q initial bits n+q initial bits (n+1)≤q initial bits (n+2) := by
      rw [(step initial bits n).2]
      have ha := digit_pos bits n (q initial bits (n+1))
      have := Nat.mul_le_mul_right (q initial bits (n+1))
        (show 1 ≤ digit bits n (q initial bits (n+1)) from ha)
      simp only [one_mul] at this
      omega
    simpa only [A,B,C,Nat.cast_add] using (show ((q initial bits n+q initial bits (n+1):ℕ):ℝ) ≤ _ by
      exact_mod_cast hx)
  have hupper : |β-ratio initial bits n|≤(A*B)⁻¹ := by
    simpa only [ratio_gap] using abs_sub_left_of_mem_uIcc (hβ n)
  have hnext : |ratio initial bits (n+1)-β|≤(B*C)⁻¹ := by
    rw [abs_sub_comm]
    simpa only [ratio_gap] using abs_sub_left_of_mem_uIcc (hβ (n+1))
  have hlower : (A*B)⁻¹-(B*C)⁻¹≤|β-ratio initial bits n| := by
    have ht := abs_sub_le (ratio initial bits (n+1)) β (ratio initial bits n)
    rw [ratio_gap] at ht
    change (A*B)⁻¹ ≤ _ at ht
    linarith only [hnext,ht]
  have hscale : |(q initial bits n:ℝ)*β-p initial bits n| =
      A*|β-ratio initial bits n| := by
    have hf : A*β-(p initial bits n:ℝ)=A*(β-ratio initial bits n) := by
      change A*β-(p initial bits n:ℝ)=A*(β-(p initial bits n:ℝ)/A)
      field_simp
    rw [show (q initial bits n:ℝ) = A from rfl,hf,abs_mul,abs_of_pos hA]
  rw [hscale]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlower hA.le)
    have he : A*((A*B)⁻¹-(B*C)⁻¹)=(C-A)/(B*C) := by
      field_simp
    rw [he,inv_eq_one_div,div_le_div_iff₀ hAB (mul_pos hB hC)]
    nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hsum)]
  · refine (mul_le_mul_of_nonneg_left hupper hA.le).trans_eq ?_
    change A*(A*B)⁻¹ = B⁻¹
    field_simp

/-- The limit is between all consecutive convergents. No digit schedule needs
to be discarded to obtain the strict growth and two winding bounds. -/
def limit : ℝ := (intervals_nonempty initial bits).choose

theorem limit_mem (n : ℕ) : limit initial bits ∈ intervals initial bits n :=
  mem_iInter.mp (intervals_nonempty initial bits).choose_spec n

def clock : ClockDenominators where
  beta := limit initial bits
  q := fun j => q initial bits (j+1)
  p := fun j => p initial bits (j+1)
  strict := strictMono_nat_of_lt_succ (fun j => (q_pos_and_next initial bits (j+1)).2)
  pos := fun j => (q_pos_and_next initial bits (j+1)).1
  growth := fun j => (q_growth_strict initial bits j).le
  lower := fun j => (interval_winding_bounds initial bits (limit_mem initial bits) (j+1)).1
  upper := fun j => (interval_winding_bounds initial bits (limit_mem initial bits) (j+1)).2

/-- The initial denominator is fixed, and the construction works for every
binary schedule of the two allowed partial quotients. -/
theorem clock_family (initial : ℕ) :
    ∃ D : (ℕ→Bool) → ClockDenominators,
      ∀ bits, (D bits).q 0 = initial+2 ∧ Irrational (D bits).beta := by
  exact ⟨clock initial, fun bits => ⟨rfl,(clock initial bits).irrational⟩⟩

theorem q_cast_one_le (n : ℕ) : (1:ℝ)≤q initial bits n := by
  exact_mod_cast (q_pos_and_next initial bits n).1

theorem radius_bound (n : ℕ) :
    |limit initial bits-ratio initial bits n| ≤ ((n:ℝ)+1)⁻¹ := by
  have hq : n+1 ≤ q initial bits (n+1) :=
    (strictMono_nat_of_lt_succ fun j => (q_pos_and_next initial bits j).2).id_le (n+1)
  have hqr : (n:ℝ)+1≤q initial bits (n+1) := by exact_mod_cast hq
  have h := abs_sub_left_of_mem_uIcc (limit_mem initial bits n)
  rw [ratio_gap] at h
  refine h.trans ((inv_le_inv₀ (mul_pos (q_pos initial bits n) (q_pos initial bits (n+1)))
    (by positivity)).2 ?_)
  exact hqr.trans (le_mul_of_one_le_left (q_pos initial bits (n+1)).le (q_cast_one_le initial bits n))

theorem continuous_state (n : ℕ) : Continuous (fun bits => state initial bits n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    let next : ((ℤ×ℕ)×(ℤ×ℕ)) × Bool → (ℤ×ℕ)×(ℤ×ℕ) := fun ⟨v,b⟩ =>
      let a := digit (fun _ => b) n v.2.2
      (v.2,(a*v.2.1+v.1.1,a*v.2.2+v.1.2))
    exact (continuous_of_discreteTopology (f := next)).comp (ih.prodMk (continuous_apply n))

theorem continuous_ratio (n : ℕ) : Continuous (fun bits => ratio initial bits n) := by
  let value : ((ℤ×ℕ)×(ℤ×ℕ)) → ℝ := fun w => (w.1.1:ℝ)/(w.1.2:ℝ)
  exact (continuous_of_discreteTopology (f := value)).comp (continuous_state initial n)

theorem continuous_limit : Continuous (limit initial) := by
  apply TendstoUniformly.continuous (F := fun n bits => ratio initial bits n) (p := atTop)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn bits
    exact (by simpa only [Real.dist_eq,abs_sub_comm] using
      (radius_bound initial bits n).trans_lt hn)
  · exact (Eventually.of_forall (continuous_ratio initial)).frequently

theorem state_eq_of_prefix {u v : ℕ→Bool} (n : ℕ) (h : ∀ j<n, u j=v j) :
    state initial u n=state initial v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n)))
    simp only [state,hn,digit,h n (Nat.lt_succ_self n)]

theorem strict_upper (j : ℕ) :
    |(q initial bits (j+1):ℝ)*limit initial bits-p initial bits (j+1)| <
      ((q initial bits (j+2):ℝ))⁻¹ := by
  let n := j+1
  have hβ := limit_mem initial bits n
  have hne : limit initial bits ≠ ratio initial bits (n+1) := by
    exact (clock initial bits).irrational.ne_rational (p initial bits (n+1)) (q initial bits (n+1))
  have hs : |limit initial bits-ratio initial bits n| <
      |ratio initial bits (n+1)-ratio initial bits n| := by
    rw [intervals,mem_uIcc] at hβ
    rcases hβ with hβ|hβ
    · have h := hβ.1.trans hβ.2
      rw [abs_of_nonneg (sub_nonneg.mpr hβ.1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_lt_sub_right (lt_of_le_of_ne hβ.2 hne) _
    · have h := hβ.1.trans hβ.2
      rw [abs_of_nonpos (sub_nonpos.mpr hβ.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [lt_of_le_of_ne hβ.1 hne.symm]
  rw [ratio_gap] at hs
  let A : ℝ := q initial bits n
  let B : ℝ := q initial bits (n+1)
  have hA : 0<A := q_pos initial bits n
  have hB : 0<B := q_pos initial bits (n+1)
  have he : A*limit initial bits-p initial bits n = A*(limit initial bits-ratio initial bits n) := by
    change A*limit initial bits-p initial bits n = A*(limit initial bits-(p initial bits n:ℝ)/A)
    field_simp
  change |A*limit initial bits-p initial bits n|<B⁻¹
  rw [he,abs_mul,abs_of_pos hA]
  refine (mul_lt_mul_of_pos_left hs hA).trans_eq ?_
  change A*(A*B)⁻¹=B⁻¹
  field_simp

private theorem split_ne {u v : ℕ→Bool} (j : ℕ)
    (hp : state initial u j = state initial v j) (hu : u j=false) (hv : v j=true) :
    limit initial u ≠ limit initial v := by
  have hq : q initial u (j+1)=q initial v (j+1) := by simp only [q,state,hp]
  have hP : p initial u (j+1)=p initial v (j+1) := by simp only [p,state,hp]
  have hq0 : q initial u j=q initial v j := congrArg (fun w => w.1.2) hp
  have hQ : q initial v (j+2)=q initial u (j+2)+q initial u (j+1) := by
    rw [(step initial u j).2,(step initial v j).2,← hq,← hq0]
    simp only [digit,hu,hv,Bool.false_eq_true,if_false,if_true,add_zero]
    ring
  intro he
  have hL := (clock initial u).lower j
  change ((q initial u (j+1):ℝ)+(q initial u (j+2):ℝ))⁻¹ ≤
    |(q initial u (j+1):ℝ)*limit initial u-p initial u (j+1)| at hL
  have hR := strict_upper initial v j
  rw [← hq,← hP,← he,hQ,Nat.cast_add,add_comm (q initial u (j+2):ℝ)] at hR
  exact (not_lt_of_ge hL) hR

/-- Distinct schedules give distinct irrational rotations. The first different
digit gives a strict separation by the upper and lower winding estimates. -/
theorem injective_limit : Function.Injective (limit initial) := by
  intro u v he
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hp := state_eq_of_prefix initial j ih
    cases hu : u j <;> cases hv : v j
    · rfl
    · exact False.elim (split_ne initial j hp hu hv he)
    · exact False.elim (split_ne initial j hp.symm hv hu he.symm)
    · rfl

end ClockConvergents

#print axioms ClockDenominators.irrational
#print axioms ClockConvergents.ratio_gap
#print axioms ClockConvergents.interval_winding_bounds
#print axioms ClockConvergents.q_growth_strict
#print axioms ClockConvergents.clock_family
#print axioms ClockConvergents.continuous_limit
#print axioms ClockConvergents.injective_limit

end
end AutonomousStrange
