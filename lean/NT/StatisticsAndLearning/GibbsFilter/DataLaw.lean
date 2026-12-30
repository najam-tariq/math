import NT.StatisticsAndLearning.GibbsFilter.Upper

namespace ParticleGibbs
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def Reading (t : ℕ) : Type :=
  match t with
  | 0 => PUnit
  | n+1 => Reading n × (Bool×Bool)

instance readingFinite (t : ℕ) : Fintype (Reading t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ t ih => letI := ih; exact inferInstanceAs (Fintype (Reading t × (Bool×Bool)))

def read : (t : ℕ) → Reading t → ℕ → Bool×Bool
  | 0, _, _ => (false,false)
  | t+1, r, i => if i=t then r.2 else read t r.1 i

def readings {t : ℕ} (y : Reading t) : Observed :=
  positiveData (fun i => (read t y i).1) (fun i => (read t y i).2)

theorem joints_prefix {D E : Observed} (t : ℕ)
    (h : ∀ i<t, (∀ θ, D.direct i θ=E.direct i θ) ∧ D.sensor i=E.sensor i)
    (x : Path t) (θ : Bool) : pathJoint D t x θ=pathJoint E t x θ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pathJoint,pathJoint,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))) x.1]
    unfold obsWeight
    rw [(h t (Nat.lt_succ_self t)).1 θ,(h t (Nat.lt_succ_self t)).2]

theorem reading_prefix (t : ℕ) (r : Reading t) (y : Bool×Bool) (i : ℕ) (hi : i<t) :
    (∀ θ, (readings (t := t+1) (r,y)).direct i θ=(readings r).direct i θ) ∧
      (readings (t := t+1) (r,y)).sensor i=(readings r).sensor i := by
  simp [readings,positiveData,read,hi.ne]

def probabilityOf (z v θ y : Bool) : ℝ :=
  (if z=θ then (4/5:ℝ) else 1/5)*sensorProb y v

theorem obsProbability_sum (θ y : Bool) :
    ∑ z : Bool×Bool, probabilityOf z.1 z.2 θ y=1 := by
  cases θ <;> cases y <;>
    rw [Fintype.sum_prod_type] <;> norm_num [Fintype.sum_bool,probabilityOf,sensorProb,bit]

def likelihood {t : ℕ} (θ : Bool) (r : Reading t) : ℝ := 2*marginalJoint (readings r) t θ

theorem likelihood_pos {t : ℕ} (θ : Bool) (r : Reading t) : 0<likelihood θ r :=
  mul_pos (by norm_num) (marginalJoint_pos _ _ _)

theorem likelihood_step {t : ℕ} (θ : Bool) (r : Reading t) :
    ∑ y : Bool×Bool, likelihood θ (t := t+1) (r,y)=likelihood θ r := by
  have hRead (y : Bool×Bool) :
      likelihood θ (t := t+1) (r,y)=2*(∑ x : Path t, ∑ u : Bool,
         pathJoint (readings r) t x θ*transProb t θ x u*probabilityOf y.1 y.2 θ u) := by
    unfold likelihood marginalJoint
    change 2*(∑ x : Path t × Bool, pathJoint (readings (t := t+1) (r,y)) (t+1) x θ)=_
    rw [Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro u _
    rw [pathJoint,joints_prefix t (reading_prefix t r y) x θ]
    simp [readings,positiveData,read,obsWeight,probabilityOf]
  simp_rw [hRead]
  rw [←mul_sum]
  unfold likelihood marginalJoint
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [←mul_sum,obsProbability_sum,mul_one,trans_sum]

theorem likelihood_total (t : ℕ) (θ : Bool) :
    ∑ r : Reading t, likelihood θ r=1 := by
  induction t with
  | zero =>
    change (∑ r : PUnit, 2*∑ x : PUnit, pathJoint (readings (t := 0) r) 0 x θ)=1
    norm_num [pathJoint]
  | succ t ih =>
    change (∑ r : Reading t × (Bool×Bool), likelihood θ (t := t+1) r)=1
    rw [Fintype.sum_prod_type]
    simp_rw [likelihood_step]
    exact ih

def dataLaw (t : ℕ) (θ : Bool) : Law (Reading t) where
  mass := likelihood θ
  nonneg r := (likelihood_pos θ r).le
  total := likelihood_total t θ

inductive Prefix : ℕ → ℕ → Type
  | empty (s : ℕ) : Prefix s s
  | next {s t : ℕ} : Prefix s t → Prefix s (t+1)

def Prefix.get {s t : ℕ} (p : Prefix s t) : Reading t → Reading s :=
  match p with
  | .empty _ => id
  | .next p => fun x => p.get x.1

def Prefix.ofLe {s t : ℕ} (h : s≤t) : Prefix s t := by
  induction t with
  | zero => have e : s=0 := Nat.eq_zero_of_le_zero h; subst s; exact empty _
  | succ t ih =>
    by_cases he : s=t+1
    · subst s; exact empty _
    · exact (ih (by omega)).next

theorem Prefix.le {s t : ℕ} (p : Prefix s t) : s≤t := by
  induction p with
  | empty => exact le_rfl
  | next p ih => exact ih.trans (Nat.le_succ _)

theorem prefix_readings {s t : ℕ} (p : Prefix s t) (r : Reading t) (i : ℕ) (hi : i<s) :
    (∀ θ, (readings r).direct i θ=(readings (p.get r)).direct i θ) ∧
      (readings r).sensor i=(readings (p.get r)).sensor i := by
  induction p with
  | empty => exact ⟨fun _ => rfl,rfl⟩
  | @next t p ih =>
    have h := reading_prefix t r.1 r.2 i (hi.trans_le p.le)
    have h' := ih r.1
    exact ⟨fun θ => (h.1 θ).trans (h'.1 θ),(h.2).trans h'.2⟩

theorem probability_prefix {s t : ℕ} (p : Prefix s t) (θ : Bool) (f : Reading s → ℝ) :
    (dataLaw t θ).mean (fun r => f (p.get r)) = (dataLaw s θ).mean f := by
  induction p with
  | empty => rfl
  | @next t p ih =>
    change (∑ r : Reading t × (Bool×Bool), likelihood θ (t := t+1) r * f (p.next.get r)) = _
    rw [Fintype.sum_prod_type (f := fun r : Reading t × (Bool×Bool) =>
      likelihood θ (t := t+1) r*f (p.next.get r))]
    simp only [Prefix.get,←sum_mul,likelihood_step]
    exact ih

theorem post_from_data {t : ℕ} (r : Reading t) (θ : Bool) :
    post (readings r) t θ=likelihood θ r/(likelihood false r+likelihood true r) := by
  unfold post likelihood
  rw [evidence_marginal,Fintype.sum_bool]
  rw [←mul_add]
  have h := add_pos (marginalJoint_pos (readings r) t false) (marginalJoint_pos (readings r) t true)
  field_simp [h.ne',(add_comm (marginalJoint (readings r) t true)
    (marginalJoint (readings r) t false)) ▸ h.ne']
  ring

theorem post_prefix {s t : ℕ} (p : Prefix s t) (r : Reading t) (θ : Bool) :
    post (readings r) s θ = post (readings (p.get r)) s θ := by
  have H (θ : Bool) : marginalJoint (readings r) s θ=marginalJoint (readings (p.get r)) s θ := by
    unfold marginalJoint
    exact sum_congr rfl fun x _ => joints_prefix s (prefix_readings p r) x θ
  unfold post
  rw [evidence_marginal,evidence_marginal]
  simp_rw [H]

theorem average_each_ratio {s t : ℕ} (p : Prefix s t) (trueParameter θ : Bool) :
    (dataLaw t trueParameter).mean (fun r =>
      (post (readings r) t θ)^2/post (readings r) s θ) ≤ 2 := by
  let F (r : Reading s) : ℝ :=
    (likelihood false r+likelihood true r)/likelihood θ r
  have he (r : Reading t) : likelihood trueParameter r *
      ((post (readings r) t θ)^2/post (readings r) s θ) ≤ likelihood θ r *F (p.get r) := by
    have p₁ := post_pos (readings r) t θ
    have p₂ := post_le_one (readings r) t θ
    have pp := post_pos (readings r) s θ
    have hSquare := mul_le_of_le_one_right p₁.le p₂
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSquare pp.le)
      (likelihood_pos trueParameter r).le
    have hZ : likelihood trueParameter r≤likelihood false r+likelihood true r := by
      cases trueParameter <;> linarith [(likelihood_pos false r).le,(likelihood_pos true r).le]
    have h2 := mul_le_mul_of_nonneg_right hZ (div_nonneg p₁.le pp.le)
    rw [pow_two]
    refine h1.trans (h2.trans_eq ?_)
    rw [post_prefix p r θ,post_from_data r θ,post_from_data (p.get r) θ]
    unfold F
    field_simp [(likelihood_pos θ (p.get r)).ne',
      (add_pos (likelihood_pos false r) (likelihood_pos true r)).ne',
      (add_pos (likelihood_pos false (p.get r)) (likelihood_pos true (p.get r))).ne']
  have hh : (dataLaw t trueParameter).mean (fun r =>
      (post (readings r) t θ)^2/post (readings r) s θ) ≤ (dataLaw t θ).mean (fun r => F (p.get r)) :=
    sum_le_sum fun r _ => he r
  rw [probability_prefix p θ F] at hh
  refine hh.trans_eq ?_
  unfold Law.mean dataLaw F
  have h (r : Reading s) :
      likelihood θ r*((likelihood false r+likelihood true r)/likelihood θ r) =
        likelihood false r+likelihood true r := by field_simp [(likelihood_pos θ r).ne']
  simp_rw [h]
  rw [sum_add_distrib,likelihood_total,likelihood_total]
  norm_num

theorem average_posterior_odds_square {s t : ℕ} (p : Prefix s t) (trueParameter : Bool) :
    (dataLaw t trueParameter).mean (fun r => squaredOdds (readings r) s t) ≤ 4 := by
  unfold squaredOdds
  rw [Law.mean_sum]
  have h₁ := average_each_ratio p trueParameter false
  have h₂ := average_each_ratio p trueParameter true
  rw [Fintype.sum_bool]
  linarith only [h₁,h₂]

#print axioms average_posterior_odds_square
end
end ParticleGibbs
