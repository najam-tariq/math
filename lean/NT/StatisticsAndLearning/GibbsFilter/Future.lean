import NT.StatisticsAndLearning.GibbsFilter.Model

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

inductive Segment : ℕ → ℕ → Type
  | empty (s : ℕ) : Segment s s
  | cons {s t : ℕ} : Segment (s+1) t → Segment s t

namespace Segment

def snoc {s t : ℕ} : Segment s t → Segment s (t+1)
  | empty s => cons (empty (s+1))
  | cons p => cons (snoc p)

def available {s t : ℕ} (h : s ≤ t) : Segment s t := by
  induction t with
  | zero => have e : s=0 := Nat.eq_zero_of_le_zero h; subst s; exact empty 0
  | succ t ih =>
    by_cases e : s=t+1
    · subst s; exact empty _
    · exact (ih (by omega)).snoc

end Segment

def back (D : Observed) {s t : ℕ} : Segment s t → (Path t → ℝ) → Path s → ℝ
  | .empty _, h => h
  | .cons p, h => (actualStep D _).q (back D p h)

def backKnown (D : Observed) (θ : Bool) {s t : ℕ} :
    (p : Segment s t) → (Path t → ℝ) → Path s → ℝ
  | .empty _, h => h
  | @Segment.cons s _ p, h => fun x =>
    ∑ y : Bool, transProb s θ x y*obsWeight D s θ y*backKnown D θ p h (x,y)

def marginalJoint (D : Observed) (t : ℕ) (θ : Bool) : ℝ := ∑ x : Path t, pathJoint D t x θ

theorem marginalJoint_pos (D : Observed) (t : ℕ) (θ : Bool) : 0 < marginalJoint D t θ := by
  have hX : Nonempty (Path t) := by
    induction t with
    | zero => exact ⟨PUnit.unit⟩
    | succ t ih => exact ⟨(Classical.choice ih,false)⟩
  exact sum_pos (fun x _ => pathJoint_pos D t x θ) ⟨Classical.choice hX,mem_univ _⟩

theorem evidence_marginal (D : Observed) (t : ℕ) :
    (model D).evidence t = ∑ θ : Bool, marginalJoint D t θ := by
  unfold Scheme.evidence
  rw [evidence_from_model]
  simp only [mul_one,pathMass,marginalJoint]
  exact sum_comm

theorem gamma_back (D : Observed) {s t : ℕ} (p : Segment s t) (g : Path t → ℝ) :
    (model D).gamma s (back D p g) = (model D).gamma t g := by
  induction p with
  | empty => rfl
  | cons p ih => exact ih g

theorem back_snoc (D : Observed) {s t : ℕ} (p : Segment s t) (h : Path (t+1) → ℝ) :
    back D p.snoc h = back D p ((actualStep D t).q h) := by
  induction p with
  | empty => rfl
  | cons p ih =>
    simp only [Segment.snoc,back,ih]

def one_path (p : ℕ) : Path p → ℝ := fun _ => 1

theorem backKnown_pos (D : Observed) (θ : Bool) {s t : ℕ} (p : Segment s t) (x : Path s) :
    0<backKnown D θ p (one_path t) x := by
  induction p with
  | empty => exact zero_lt_one
  | @cons s t p ih =>
    unfold backKnown
    apply sum_pos _ ⟨false,mem_univ _⟩
    intro y _
    exact mul_pos (mul_pos (by linarith [(trans_bounds s θ x y).1])
      (by linarith [(weight_bounds D s θ y).1])) (ih (x,y))

theorem back_mono (D : Observed) {s t : ℕ} (p : Segment s t) {f g : Path t → ℝ}
    (h : ∀ x, f x ≤ g x) (x : Path s) : back D p f x ≤ back D p g x := by
  induction p with
  | empty => exact h _
  | cons p ih => exact Scheme.q_mono (actualStep D _) (ih h) x

theorem back_mul (D : Observed) {s t : ℕ} (p : Segment s t) (c : ℝ) (f : Path t → ℝ) :
    back D p (fun x => c*f x) = fun x => c*back D p f x := by
  induction p with
  | empty => rfl
  | @cons s t p ih =>
    funext x
    simp only [back,ih,Scheme.q_mul]

theorem back_abs (D : Observed) {s t : ℕ} (p : Segment s t) {f : Path t → ℝ}
    (h : ∀ x, |f x| ≤ 1) (x : Path s) :
    |back D p f x| ≤ back D p (one_path t) x := by
  apply abs_le.2
  constructor
  · have hA := back_mono D p (f := fun y => (-1:ℝ)*one_path t y) (g := f)
        (fun y => by simpa [one_path] using (abs_le.mp (h y)).1) x
    rw [back_mul] at hA
    simpa using hA
  · exact back_mono D p (fun y => (abs_le.mp (h y)).2) x

theorem joint_back (D : Observed) {s t : ℕ} (p : Segment s t) (g : Path t → ℝ) (x : Path s) :
    pathMass D s x*back D p g x =
      ∑ θ : Bool, pathJoint D s x θ*backKnown D θ p g x := by
  induction p with
  | empty =>
    unfold pathMass back backKnown
    rw [sum_mul]
  | @cons s t p ih =>
    rw [back,q_joint]
    simp_rw [ih]
    rw [sum_comm]
    apply sum_congr rfl
    intro θ _
    rw [backKnown,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [pathJoint]
    ring

theorem marginal_back (D : Observed) (θ : Bool) {s t : ℕ} (p : Segment s t) (g : Path t → ℝ) :
    ∑ x : Path s, pathJoint D s x θ*backKnown D θ p g x =
      ∑ y : Path t, pathJoint D t y θ*g y := by
  induction p with
  | empty => rfl
  | @cons s t p ih =>
    have he (x : Path s) : pathJoint D s x θ*backKnown D θ (.cons p) g x =
        ∑ y : Bool, pathJoint D (s+1) (x,y) θ*backKnown D θ p g (x,y) := by
      rw [backKnown,mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [pathJoint]
      ring
    simp_rw [he]
    rw [show (∑ x : Path s, ∑ y : Bool, pathJoint D (s+1) (x,y) θ * backKnown D θ p g (x,y)) =
      ∑ z : Path (s+1), pathJoint D (s+1) z θ * backKnown D θ p g z by
        exact (Fintype.sum_prod_type (fun z : Path s × Bool => pathJoint D (s+1) z θ * backKnown D θ p g z)).symm]
    exact ih g

theorem likelihood_last (D : Observed) (θ : Bool) {s t : ℕ} (p : Segment s t)
    {x x' : Path s} (he : last s x=last s x') :
    backKnown D θ p (one_path t) x=backKnown D θ p (one_path t) x' := by
  induction p with
  | empty => rfl
  | @cons s t p ih =>
    simp only [backKnown]
    apply sum_congr rfl
    intro y _
    have hA : transProb s θ x y=transProb s θ x' y := by simp [transProb,he]
    rw [hA,ih (x := (x,y)) (x' := (x',y)) rfl]

theorem likelihood_ratio_three (D : Observed) (θ : Bool) {s t : ℕ} (p : Segment s t)
    (x x' : Path s) : backKnown D θ p (one_path t) x ≤ 3*backKnown D θ p (one_path t) x' := by
  cases p with
  | empty => norm_num [backKnown,one_path]
  | @cons s t p =>
    simp only [backKnown,mul_sum]
    apply sum_le_sum
    intro y _
    have he := likelihood_last D θ p (x := (x,y)) (x' := (x',y)) rfl
    rw [he]
    have hh : transProb s θ x y ≤ 3*transProb s θ x' y :=
      by linarith [(trans_bounds s θ x y).2,(trans_bounds s θ x' y).1]
    have hu := mul_le_mul_of_nonneg_right hh (by
      have := (weight_bounds D s θ y).1; linarith : 0 ≤ obsWeight D s θ y)
    exact (mul_le_mul_of_nonneg_right hu (backKnown_pos D θ p (x',y)).le).trans_eq (by ring)

theorem likelihood_mean_three (D : Observed) (θ : Bool) {s t : ℕ} (p : Segment s t) (x : Path s) :
    backKnown D θ p (one_path t) x ≤ 3*(marginalJoint D t θ/marginalJoint D s θ) := by
  have hz := marginalJoint_pos D s θ
  have ht : marginalJoint D t θ = ∑ y : Path s, pathJoint D s y θ*backKnown D θ p (one_path t) y := by
    rw [marginal_back]
    simp [marginalJoint,one_path]
  rw [←mul_div_assoc,le_div_iff₀ hz,ht,show marginalJoint D s θ = (∑ y : Path s, pathJoint D s y θ) by rfl,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  have H := mul_le_mul_of_nonneg_right (likelihood_ratio_three D θ p x a) (pathJoint_pos D s a θ).le
  exact H.trans_eq (by ring)

def post (D : Observed) (t : ℕ) (θ : Bool) : ℝ :=
  marginalJoint D t θ/(model D).evidence t

theorem post_pos (D : Observed) (t : ℕ) (θ : Bool) : 0<post D t θ :=
  div_pos (marginalJoint_pos D t θ) ((model D).evidence_pos t)

theorem post_sum (D : Observed) (t : ℕ) : ∑ θ : Bool, post D t θ=1 := by
  unfold post
  rw [←sum_div,←evidence_marginal,div_self ((model D).evidence_pos t).ne']

theorem post_le_one (D : Observed) (t : ℕ) (θ : Bool) : post D t θ ≤ 1 := by
  rw [←post_sum D t]
  exact single_le_sum (fun a _ => (post_pos D t a).le) (mem_univ _)

theorem path_predictive_bound (D : Observed) {s t : ℕ} (p : Segment s t) (x : Path s)
    (B : ℝ) (hB : ∀ θ, post D t θ/post D s θ ≤ B) :
    back D p (one_path t) x ≤ (3*B)*((model D).evidence t/(model D).evidence s) := by
  have hs := (model D).evidence_pos s
  have ht := (model D).evidence_pos t
  have hpm := pathMass_pos D s x
  have hre (θ : Bool) : marginalJoint D t θ/marginalJoint D s θ =
      (post D t θ/post D s θ)*((model D).evidence t/(model D).evidence s) := by
    unfold post
    field_simp [hs.ne',ht.ne',(marginalJoint_pos D s θ).ne']
  have H : back D p (one_path t) x =
      ∑ θ : Bool, (gibbs D s x).mass θ*backKnown D θ p (one_path t) x := by
    calc
      _ = (∑ θ : Bool, pathJoint D s x θ*backKnown D θ p (one_path t) x)/pathMass D s x := by
        apply (eq_div_iff hpm.ne').2
        rw [mul_comm, joint_back]
      _ = _ := by rw [sum_div]; simp only [gibbs,div_mul_eq_mul_div]
  rw [H]
  have hh : (∑ θ : Bool, (gibbs D s x).mass θ*
        ((3*B)*((model D).evidence t/(model D).evidence s))) =
      (3*B)*((model D).evidence t/(model D).evidence s) := by
    rw [←sum_mul,(gibbs D s x).total,one_mul]
  rw [←hh]
  apply sum_le_sum
  intro θ _
  apply mul_le_mul_of_nonneg_left _ ((gibbs D s x).nonneg θ)
  have hR := likelihood_mean_three D θ p x
  rw [hre] at hR
  have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB θ) (by norm_num : (0:ℝ) ≤ 3))
    (div_nonneg ht.le hs.le)
  rw [mul_assoc] at hC
  exact hR.trans hC

theorem controlled_back (D : Observed) (B : ℝ) (t : ℕ) (g : Path t → ℝ)
    (h : ∀ {s : ℕ} (p : Segment s t) (x : Path s), |back D p g x| ≤ B/(model D).evidence s) :
    (model D).Controlled B t g := by
  induction t with
  | zero => exact True.intro
  | succ t ih =>
    refine ⟨h (Segment.empty (t+1)),?_⟩
    apply ih
    intro s p x
    exact (congrFun (back_snoc D p g) x ▸ h p.snoc x)

theorem normalized_controlled (D : Observed) {B : ℝ}
    (hB : ∀ {s t : ℕ} (p : Segment s t) (θ : Bool), post D t θ/post D s θ ≤ B)
    (t : ℕ) {f : Path t → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (model D).Controlled (3*B) t (fun x => f x/(model D).evidence t) := by
  apply controlled_back D
  intro s p x
  have ht := (model D).evidence_pos t
  have hs := (model D).evidence_pos s
  simp_rw [div_eq_mul_inv,mul_comm _ ((model D).evidence t)⁻¹]
  rw [back_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr ht.le)]
  have hA := back_abs D p hf x
  have hC := path_predictive_bound D p x B (hB p)
  exact (mul_le_mul_of_nonneg_left (hA.trans hC) (inv_nonneg.mpr ht.le)).trans_eq
    (by field_simp [ht.ne',hs.ne'])

end
end ParticleGibbs
