module

public import Witness.QuadPerpendicular

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


abbrev AxisGroup (Q : QuadraticForm K E) := project (orth (plane Q))

def Match (F : MulAut (AxisGroup Q)) (g k : Omega (plane Q)) :=
  F (bar _ g)=bar _ k

def Stable (h : TwoPairs Q) (F : MulAut (AxisGroup Q)) :=
  ∀ a, F a∈pointGroup Q h ↔ a∈pointGroup Q h

abbrev axis (g : Omega (plane Q)) := g.val.val (left K E)

variable {F : MulAut (AxisGroup Q)} {g k i j : Omega (plane Q)}

theorem match_div (ha : Match Q F g k) (hb : Match Q F i j) :
    Match Q F (g⁻¹*i) (k⁻¹*j) := by
  unfold Match at *
  rw [map_mul,map_inv,map_mul,map_inv,ha,hb,map_mul,map_inv]

theorem match_mul (ha : Match Q F g k) (hb : Match Q F i j) :
    Match Q F (g*i) (k*j) := by
  unfold Match at *
  rw [map_mul,map_mul,ha,hb,map_mul]

theorem axis_hits [Finite K] (h : TwoPairs Q) (g i : Omega (plane Q)) :
    Hits (pointGroup Q h) (bar _ (g⁻¹*i)) ↔ polar (plane Q) (axis Q g) (axis Q i)=0 := by
  rw [hits_iff,←left_pair Q]
  rw [←preserve _ g.val]
  change polar _ _ (g.val.val (g.val.val.symm (axis Q i)))=0 ↔ _
  rw [LinearEquiv.apply_symm_apply]

variable [Finite K]

theorem match_perp (h : TwoPairs Q) (hf : Stable Q h F)
    (ha : Match Q F g k) (hb : Match Q F i j) :
    polar (plane Q) (axis Q g) (axis Q i)=0 ↔ polar (plane Q) (axis Q k) (axis Q j)=0 := by
  have ht := match_div Q ha hb
  unfold Match at ht
  rw [←axis_hits Q h,←axis_hits Q h,←ht,hits_image F hf]

theorem match_height (h : TwoPairs Q) (hf : Stable Q h F)
    (ha : Match Q F g k) : (axis Q g).2.1=0 ↔ (axis Q k).2.1=0 := by
  unfold Match at ha
  rw [axis,axis,←hits_iff Q h,←hits_iff Q h,←ha,hits_image F hf]

theorem match_axis (h : TwoPairs Q) (hr : Regular Q) (hf : Stable Q h F)
    (ha : Match Q F g k) (hb : Match Q F i j)
    (c : K) (hc : axis Q i=c • axis Q g) :
    ∃ b : K, axis Q j=b • axis Q k := by
  have hv : (g⁻¹*i).val.val (left K E)=c • left K E := by
    change g.val.val.symm (axis Q i)=_
    rw [hc,map_smul,axis,LinearEquiv.symm_apply_apply]
  have he := match_div Q ha hb
  unfold Match at he
  have hs : ∀ a∈pointGroup Q h, bar _ (k⁻¹*j)*a*(bar _ (k⁻¹*j))⁻¹∈pointGroup Q h := by
    intro a
    obtain ⟨t,rfl⟩ := F.surjective a
    intro ht
    rw [←he,←map_inv,←map_mul,←map_mul]
    exact (hf _).mpr (point_line Q h _ ⟨_,hv⟩ _ ((hf _).mp ht))
  obtain ⟨b,hb⟩ := (normal_axis Q h hr _).mp hs
  change k.val.val.symm (axis Q j)=_ at hb
  exact ⟨b,(k.val.val.symm_apply_eq.mp hb).trans (map_smul _ _ _)⟩

#print axioms match_perp
#print axioms match_axis

end
end HS.AlmostSimple.Quadratic
