import NT.NetworkScience.SynchronizationScore.Threshold
import NT.NetworkScience.SynchronizationScore.Coercivity
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace DCB
open Finset Set Filter
open scoped BigOperators Topology
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def MeanZero (V : Type*) [Fintype V] : Submodule ℝ (V→ℝ) where
  carrier := {p | ∑ v,p v=0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ v,x v)=0 at hx
    change (∑ v,y v)=0 at hy
    simp [Pi.add_apply,Finset.sum_add_distrib,hx,hy]
  smul_mem' := by
    intro c x hx
    change (∑ v,x v)=0 at hx
    simp [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,hx]

def zeroMeanLaplace (ta he : E→V) : MeanZero V →ₗ[ℝ] MeanZero V where
  toFun p := ⟨laplace ta he p,zero_sum_divFlow ta he _⟩
  map_add' x y := by
    apply Subtype.ext
    funext v
    change laplace ta he ((x:V→ℝ)+(y:V→ℝ)) v=
      (laplace ta he x+laplace ta he y) v
    simp only [laplace,divFlow,drop,Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  map_smul' a x := by
    apply Subtype.ext
    funext v
    change laplace ta he (a•(x:V→ℝ)) v=(a•laplace ta he x) v
    simp only [laplace,divFlow,drop,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring

theorem zeroMeanLaplace_injective (ta he : E→V)
    (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w) :
    Function.Injective (zeroMeanLaplace ta he) := by
  obtain ⟨m,hm,hc⟩ := coercivity ta he hconn
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hne
  have hz : ∑ v,((x:V→ℝ)-(y:V→ℝ)) v=0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
    rw [show (∑ v,(x:V→ℝ) v)=0 from x.property,
      show (∑ v,(y:V→ℝ) v)=0 from y.property,sub_zero]
  have hxy : laplace ta he (x:V→ℝ)=laplace ta he (y:V→ℝ) := congrArg Subtype.val h
  have hd := gradient_unique ta he hxy
  have hnull : edgeSq ta he ((x:V→ℝ)-(y:V→ℝ))=0 := by
    unfold edgeSq
    rw [drop_sub,hd]
    simp
  have hpos := mul_pos hm (vertexSq_pos hne)
  exact (not_le_of_gt hpos) ((hc _ hz).trans hnull.le)

/-- The restricted Laplacian has a continuous linear inverse. Its
output is the unique mean-zero solution, identifying the usual
pseudoinverse on the balanced frequency space. -/
def balancedPoisson (ta he : E→V)
    (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w) :
    MeanZero V ≃L[ℝ] MeanZero V :=
  (LinearEquiv.ofBijective (zeroMeanLaplace ta he)
    ⟨zeroMeanLaplace_injective ta he hconn,
      LinearMap.surjective_of_injective (zeroMeanLaplace_injective ta he hconn)⟩
    ).symm.toContinuousLinearEquiv

theorem balancedPoisson_solves (ta he : E→V)
    (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w)
    (w : MeanZero V) : laplace ta he (balancedPoisson ta he hconn w : V→ℝ)=(w:V→ℝ) := by
  let h := zeroMeanLaplace_injective ta he hconn
  let L := LinearEquiv.ofBijective (zeroMeanLaplace ta he)
    ⟨h, LinearMap.surjective_of_injective h⟩
  exact congrArg Subtype.val (L.apply_symm_apply w)

theorem open_high_score {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty E]
    (ta he : E→V) (hconn : ∀ z : V→ℝ,(∀ e,drop ta he z e=0) → ∀ v w,z v=z w)
    (q : V→ℝ) (w : MeanZero V) (e : E) {C : ℝ}
    (hL : laplace ta he q=(w:V→ℝ)) (hC : C < |drop ta he q e|) :
    ∀ᶠ f : MeanZero V in 𝓝 w, ∃ s : ℝ, C<s ∧ HasScore ta he (f:V→ℝ) s := by
  let P := balancedPoisson ta he hconn
  let B (f : MeanZero V) : ℝ := |drop ta he (P f : V→ℝ) e|
  have hB : Continuous B := by
    have hd : Continuous (fun p : V→ℝ=>|drop ta he p e|) := by unfold drop; fun_prop
    exact hd.comp (continuous_subtype_val.comp P.continuous)
  have hd := gradient_unique ta he ((balancedPoisson_solves ta he hconn w).trans hL.symm)
  have hbase : C<B w := by dsimp [B,P]; rwa [hd]
  filter_upwards [continuousAt_const.eventually_lt hB.continuousAt hbase] with f hf
  exact ⟨_,hf.trans_le (edgeMax_ge (drop ta he (P f : V→ℝ)) e),
    ⟨P f,balancedPoisson_solves ta he hconn f,rfl⟩⟩

#print axioms balancedPoisson_solves
#print axioms open_high_score

end
end DCB
