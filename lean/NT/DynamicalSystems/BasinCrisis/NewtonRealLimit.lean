import NT.DynamicalSystems.BasinCrisis.NewtonPairedMesh
import NT.DynamicalSystems.BasinCrisis.NewtonStripReflection

namespace BasinCrisis
namespace CoupledNewtonData

open Filter Set Metric
open scoped Topology ComplexConjugate
noncomputable section

/-- Reality is imposed on the embedding, its tangent, the logarithmic
scale, and both physical parameters of the fixed-strip state. -/
def NewtonLimitState.Real {s : ℝ} (x : NewtonLimitState s) : Prop :=
  (∀ z, x.1 (newtonConjPoint s z) = star (x.1 z)) ∧
  (∀ z, x.2.1 (newtonConjPoint s z) = star (x.2.1 z)) ∧
  (∀ z, x.2.2.1 (newtonConjPoint s z) = conj (x.2.2.1 z)) ∧
  conj x.2.2.2.1 = x.2.2.2.1 ∧ conj x.2.2.2.2 = x.2.2.2.2

theorem NewtonLimitState.real_closed (s : ℝ) : IsClosed {x : NewtonLimitState s | x.Real} := by
  have e (z : fourierStrip s) : Continuous (fun x : NewtonLimitState s => x.1 z) :=
    (continuous_eval_const z).comp continuous_fst
  have t (z : fourierStrip s) : Continuous (fun x : NewtonLimitState s => x.2.1 z) :=
    (continuous_eval_const z).comp (continuous_fst.comp continuous_snd)
  have l (z : fourierStrip s) : Continuous (fun x : NewtonLimitState s => x.2.2.1 z) :=
    (continuous_eval_const z).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have m : Continuous (fun x : NewtonLimitState s => x.2.2.2.1) := by fun_prop
  have v : Continuous (fun x : NewtonLimitState s => x.2.2.2.2) := by fun_prop
  have he : IsClosed {x : NewtonLimitState s | ∀ z, x.1 (newtonConjPoint s z) = star (x.1 z)} := by
    rw [setOf_forall]
    exact isClosed_iInter (fun z => isClosed_eq (e (newtonConjPoint s z)) (continuous_star.comp (e z)))
  have ht : IsClosed {x : NewtonLimitState s | ∀ z, x.2.1 (newtonConjPoint s z) = star (x.2.1 z)} := by
    rw [setOf_forall]
    exact isClosed_iInter (fun z => isClosed_eq (t (newtonConjPoint s z)) (continuous_star.comp (t z)))
  have hl : IsClosed {x : NewtonLimitState s | ∀ z, x.2.2.1 (newtonConjPoint s z) = conj (x.2.2.1 z)} := by
    rw [setOf_forall]
    exact isClosed_iInter (fun z => isClosed_eq (l (newtonConjPoint s z)) (Complex.conjCLE.continuous.comp (l z)))
  exact he.inter (ht.inter (hl.inter
    ((isClosed_eq (Complex.conjCLE.continuous.comp m) m).inter
      (isClosed_eq (Complex.conjCLE.continuous.comp v) v))))

theorem NewtonLimitState.real_of_tendsto {ι : Type*} {f : Filter ι} [f.NeBot]
    {s : ℝ} {x : ι → NewtonLimitState s} {y : NewtonLimitState s}
    (h : Tendsto x f (𝓝 y)) (hr : ∀ᶠ i in f, (x i).Real) : y.Real :=
  (NewtonLimitState.real_closed s).mem_of_tendsto h hr

/-- Once the real admissible steps exist on the mesh, the zero-residual
limit is real as a fixed-strip state. -/
theorem newton_real_paired_mesh_iteration {s : ℝ} {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [NormedAddCommGroup Y₂]
    (x0 : NewtonLimitState s) (E : ℕ → NewtonLimitState s → ℝ)
    (observe : NewtonLimitState s → Y₁ × Y₂)
    (Admissible : ℕ → NewtonLimitState s → Prop)
    (Step : ℕ → NewtonLimitState s → NewtonLimitState s → Prop)
    {r K₀ a : ℝ} (hr : 0 < r) (hK₀ : 2 ≤ K₀) (ha : 1 ≤ a)
    (hStart : Admissible 0 x0) (hReal : x0.Real)
    (hCont : ContinuousOn observe (closedBall x0 r))
    (hObs : ∀ n x, Admissible n x → dist x x0 ≤ r → ‖observe x‖ ≤ E n x) :
    ∃ q σ : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < σ ∧ σ ≤ 1/8 ∧
    2*σ ≤ newtonTolerance (K₀^114) (a^114) q 0 ∧
    (E 0 x0 ≤ 2*σ →
      (∀ n x, Admissible n x → x.Real → dist x x0 ≤ r →
        E n x ≤ newtonTolerance (K₀^114) (a^114) q n →
        ∃ y, Admissible (n+1) y ∧ y.Real ∧ Step n x y ∧
          dist x y ≤ (K₀*a^n)^50*E n x ∧ E (n+1) y ≤ (K₀*a^n)^114*(E n x)^2) →
      ∃ (x : ℕ → NewtonLimitState s) (xLim : NewtonLimitState s),
        x 0 = x0 ∧
        (∀ n, Admissible n (x n) ∧ (x n).Real ∧ Step n (x n) (x (n+1)) ∧
          E n (x n) ≤ newtonTolerance (K₀^114) (a^114) q n ∧ dist (x n) x0 ≤ r) ∧
        Tendsto x atTop (𝓝 xLim) ∧ xLim.Real ∧ dist xLim x0 ≤ r ∧ observe xLim=0) := by
  obtain ⟨q,σ,hq,hq₁,hσ,hσ₁,hinit,hIter⟩ := newton_paired_mesh_iteration x0 E observe
    (fun n x => Admissible n x ∧ x.Real) Step hr hK₀ ha ⟨hStart,hReal⟩ hCont
    (fun n x hx hb => hObs n x hx.1 hb)
  refine ⟨q,σ,hq,hq₁,hσ,hσ₁,hinit,?_⟩
  intro hSeed hStep
  obtain ⟨x,y,h0,hx,hlim,hball,hzero⟩ := hIter hSeed (by
    intro n x hx hb he
    obtain ⟨y,hy,hyr,hs,hd,hz⟩ := hStep n x hx.1 hx.2 hb he
    exact ⟨y,⟨hy,hyr⟩,hs,hd,hz⟩)
  refine ⟨x,y,h0,?_,hlim,NewtonLimitState.real_of_tendsto hlim
    (Eventually.of_forall fun n => (hx n).1.2),hball,hzero⟩
  exact fun n => ⟨(hx n).1.1,(hx n).1.2,(hx n).2⟩

#print axioms NewtonLimitState.real_closed
#print axioms newton_real_paired_mesh_iteration

end
end CoupledNewtonData
end BasinCrisis
