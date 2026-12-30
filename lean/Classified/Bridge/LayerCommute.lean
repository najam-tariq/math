module

public import Bridge.RootFrames
import CFSG.LieType.HighestRoot.CentChevalley

public section
namespace HS.Classified.Layers
open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open OrbitDifference
open scoped commutatorElement
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {τ : Tag} {d : ℕ} (w : Frame τ d)
variable {K : Type} [Field K]

@[expose] noncomputable def point (K : Type) [Field K] (v : Vec τ) :
    Multiplicative K →* adjointGroup τ K :=
  (pinnedHom τ K v).codRestrict _ (fun x => pinnedX_mem_adjointGroup _ _)

theorem point_inj (K : Type) [Field K] (v : Vec τ) : Function.Injective (point K v) := by
  intro x y he
  exact pinnedHom_injective τ K v (congrArg Subtype.val he)

theorem point_apply (v : Vec τ) (x : Multiplicative K) :
    (point K v x).val = pinnedX τ K v x.toAdd := by rfl

theorem Frame.grade {v : Vec τ} (hv : IsRoot τ v) : v w.k ≤ 2 := by
  by_contra! ht
  exact ht.ne ((congrFun (w.top _ hv ht.le) w.k).trans w.height).symm

theorem Frame.only {x y : Vec τ} (hx : 1 ≤ x w.k) (hy : 1 ≤ y w.k)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : IsRoot τ (m • x + n • y)) :
    m = 1 ∧ n = 1 ∧ x+y = w.z := by
  have he := w.grade h
  have hg : (m • x + n • y) w.k = (m:ℤ) * x w.k + (n:ℤ) * y w.k := by
    simp [smul_eq_mul]
  rw [hg] at he
  have hx' : (m:ℤ) ≤ m * x w.k := le_mul_of_one_le_right (by omega) hx
  have hy' : (n:ℤ) ≤ n * y w.k := le_mul_of_one_le_right (by omega) hy
  obtain ⟨rfl,rfl⟩ : m=1 ∧ n=1 := by omega
  simp only [one_smul] at h
  exact ⟨rfl,rfl,w.top _ h (by rw [Pi.add_apply]; omega)⟩

theorem Frame.commute {x y : Vec τ} (hx : IsRoot τ x) (hy : IsRoot τ y)
    (gx : 1 ≤ x w.k) (gy : 1 ≤ y w.k) (hne : x ≠ y) (hs : x+y ≠ w.z)
    (b c : Multiplicative K) : Commute (point K x b) (point K y c) := by
  have hneg : x ≠ -y := by
    intro h
    have he := congrFun h w.k
    rw [Pi.neg_apply] at he
    omega
  refine Subtype.ext (CFSG.LieType.HighestRoot.commute_of_forall_not_isRoot hx hy hne hneg
    (fun _ _ a b h => hs (w.only gx gy a b h).2.2)
    (mem_rootSubgroup.mpr ⟨b.toAdd,rfl⟩) (mem_rootSubgroup.mpr ⟨c.toAdd,rfl⟩)).eq

theorem Frame.uc (i j : Fin d) (hij : i ≠ j) (b c : Multiplicative K) :
    Commute (point K (w.u i) b) (point K (w.u j) c) := by
  refine w.commute (w.hu i) (w.hu j) (w.u1 i).ge (w.u1 j).ge (w.inj.ne hij) ?_ b c
  exact fun h => w.neq i j (add_right_cancel (h.trans (w.complement j).symm))

theorem Frame.vc (i j : Fin d) (hij : j ≠ i) (b c : Multiplicative K) :
    Commute (point K (w.v i) b) (point K (w.u j) c) := by
  refine w.commute (w.hv i) (w.hu j) (w.v1 i).ge (w.u1 j).ge (Ne.symm (w.neq j i)) ?_ b c
  exact fun h => hij (w.inj (add_left_cancel (h.trans (w.complement i).symm)))

theorem Frame.uz (i : Fin d) (b c : Multiplicative K) :
    Commute (point K (w.u i) b) (point K w.z c) := by
  refine w.commute (w.hu i) w.hz (w.u1 i).ge (by rw [w.height]; decide) ?_ ?_ b c
  · intro he
    have hv := w.u1 i
    rw [he,w.height] at hv; contradiction
  · intro he
    exact (w.hu i).ne_zero (add_right_cancel (he.trans (zero_add w.z).symm))

#print axioms Frame.uc
#print axioms Frame.vc
#print axioms Frame.uz
end HS.Classified.Layers
