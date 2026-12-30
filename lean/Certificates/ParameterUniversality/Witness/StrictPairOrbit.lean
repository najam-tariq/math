import Witness.StrictSecantProduct
import Witness.FlipCoordinateTransport

namespace FeigenbaumTangency.LanfordFlipBox
open Set Function Filter
open scoped Topology
noncomputable section

def PairedSides (g : ℝ→ℝ) (c x : ℝ) (k : ℕ) : Prop :=
  ∀ j<k, c ∉ uIcc ((g^[j]) x) ((g^[j+k]) x)

def NoFullContact (g : ℝ→ℝ) (c : ℝ) : Prop :=
  ∀ k : ℕ, 0<k → ∀ x∈Icc (0:ℝ) 1, minimalPeriod g x=k*2 →
    PairedSides g c x k → deriv (g^[k*2]) x<1

variable {g : ℝ→ℝ} {x r : ℝ} {k : ℕ}

private theorem strict_step {a b A B u v : ℝ}
    (hab : 0<a*b) (hAB : 0<A*B) (h : A*B*u^2≤v^2)
    {w : ℝ} (hstep : a*b*v^2<w^2) :
    0<a*A*(b*B) ∧ a*A*(b*B)*u^2<w^2 := by
  rw [show a*A*(b*B)=(a*b)*(A*B) by ring,mul_assoc (a*b)]
  exact ⟨mul_pos hab hAB,(mul_le_mul_of_nonneg_left h hab.le).trans_lt hstep⟩

theorem StrictSlope.pair_orbit (H : StrictSlope g r) (hk : 0<k)
    (hper : minimalPeriod g x=k*2) (hs : PairedSides g 0 x k)
    (hreg : ∀ j : ℕ, |(g^[j]) x|≤r ∧ DifferentiableAt ℝ g ((g^[j]) x)) :
    ∃ μ : ℝ, μ<1 ∧ HasDerivAt (g^[k*2]) μ x := by
  let y := (g^[k]) x
  have hf : (g^[k]) y=x := by
    have hh := isPeriodicPt_minimalPeriod g x
    rw [hper] at hh
    change (g^[k*2]) x=x at hh
    rw [iterate_mul,iterate_succ_apply',iterate_one] at hh
    exact hh
  have hne : x≠y := by
    intro e
    have he : IsPeriodicPt g k x := e.symm
    have h := he.minimalPeriod_le hk
    omega
  have hneq (j : ℕ) (hj : j≤k) : (g^[j]) x≠(g^[j]) y := by
    intro he
    have h := congrArg (g^[k-j]) he
    simp only [←iterate_add_apply,Nat.sub_add_cancel hj] at h
    exact hne (h.trans hf).symm
  have hy (j : ℕ) : |(g^[j]) y|≤r ∧ DifferentiableAt ℝ g ((g^[j]) y) := by
    simpa only [iterate_add_apply,y] using hreg (j+k)
  let D := fun j u => deriv (g^[j]) u
  have hd (z : ℝ) (h : ∀ j : ℕ, DifferentiableAt ℝ g ((g^[j]) z)) (j : ℕ) :
      DifferentiableAt ℝ (g^[j]) z := by
    induction j with
    | zero => exact differentiableAt_id
    | succ j ih =>
      rw [iterate_succ']
      exact (h j).comp _ ih
  have dx := hd x (fun j => (hreg j).2)
  have dy := hd y (fun j => (hy j).2)
  have hD (j : ℕ) (hj : j≤k) :
      0<D j x*D j y ∧
      D j x*D j y*(x-y)^2≤((g^[j]) x-(g^[j]) y)^2 ∧
      (0<j → D j x*D j y*(x-y)^2<((g^[j]) x-(g^[j]) y)^2) := by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      have hj' : j<k := hj
      have hside := hs j hj'
      rw [iterate_add_apply] at hside
      obtain ⟨ha,hb⟩ := H.compare (hreg j).1 (hy j).1 (hneq j hj'.le) hside
      have h := strict_step ha (ih hj'.le).1 (ih hj'.le).2.1 hb
      unfold D at *
      rw [iterate_succ',deriv_comp _ (hreg j).2 (dx j),deriv_comp _ (hy j).2 (dy j)]
      exact ⟨h.1,h.2.le,fun _ => h.2⟩
  have hb := (hD k le_rfl).2.2 hk
  rw [hf,show (g^[k]) x=y from rfl,show (y-x)^2=(x-y)^2 by ring] at hb
  have hl : D k x*D k y<1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) (sq_nonneg (x-y))
  refine ⟨D k y*D k x,by rwa [mul_comm],?_⟩
  rw [iterate_mul,iterate_succ',iterate_one]
  exact (dy k).hasDerivAt.comp x (dx k).hasDerivAt

#print axioms StrictSlope.pair_orbit
end
end FeigenbaumTangency.LanfordFlipBox
