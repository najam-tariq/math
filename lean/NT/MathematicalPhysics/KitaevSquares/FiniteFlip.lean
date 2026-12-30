import NT.MathematicalPhysics.KitaevSquares.Resolvent
import NT.MathematicalPhysics.KitaevSquares.Reset

namespace LocalSquares

open Finset

noncomputable section

def prev {m : ℕ} (v : V m) : V m :=
  if h : v.val=0 then ⟨12*m-1,by have := v.isLt; omega⟩ else ⟨v.val-1,by have := v.isLt; omega⟩

theorem prev_next {m : ℕ} (v : V m) : prev (next v)=v := by
  have hv := v.isLt
  apply Fin.ext
  unfold next
  by_cases h : v.val+1<12*m
  · simp [h,prev]
  · simp [h,prev]
    omega

theorem bit_change_le (a b : Bool) : |bit a-bit b|≤1 := by cases a <;> cases b <;> norm_num [bit]

theorem weight_nonneg {m : ℕ} (i : V m) : 0≤weight i := by unfold weight; split <;> norm_num
theorem weight_le_two {m : ℕ} (i : V m) : weight i≤2 := by unfold weight; split <;> norm_num

theorem perimeter_one_site {m : ℕ} (hm : 0<m) (s t : Spin m) (v : V m)
    (h : ∀ i, i≠v → s i=t i) :
    |perimeterEnergy hm s-perimeterEnergy hm t|≤5 := by
  let E : Finset (V m) := {v,prev v}
  have hEq (i : V m) (hi : i∉E) : bad s i=bad t i := by
    have hj : next i≠v := by
      intro h'
      have he := congrArg prev h'
      rw [prev_next] at he
      exact hi (by simp [E,he])
    unfold bad
    rw [h i (fun he=>hi (by simp [E,he])),h (next i) hj]
  have hsum : |∑ i : V m, (weight i*bit (bad s i)-weight i*bit (bad t i))|≤4 := by
    have hA (i : V m) : |weight i*bit (bad s i)-weight i*bit (bad t i)|≤2 := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (weight_nonneg i)]
      exact (mul_le_mul_of_nonneg_left (bit_change_le _ _) (weight_nonneg i)).trans
        (by simpa only [mul_one] using weight_le_two i)
    have hEq' :
        ∑ i : V m, (weight i*bit (bad s i)-weight i*bit (bad t i)) =
        ∑ i∈E, (weight i*bit (bad s i)-weight i*bit (bad t i)) :=
      (sum_subset (subset_univ E) (fun i _ hi=>by rw [hEq i hi,sub_self])).symm
    rw [hEq']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _=>hA i)).trans ?_)
    have hc : E.card≤2 := (card_insert_le _ _).trans (by simp)
    simp only [sum_const,nsmul_eq_mul]
    exact_mod_cast (show E.card*2≤4 by omega)
  have hde : perimeterEnergy hm s-perimeterEnergy hm t =
      (∑ i : V m, (weight i*bit (bad s i)-weight i*bit (bad t i)))+
        (bit (s (pin hm))-bit (t (pin hm))) := by
    unfold perimeterEnergy
    rw [sum_sub_distrib]
    ring
  rw [hde]
  exact (abs_add_le _ _).trans (by linarith [bit_change_le (s (pin hm)) (t (pin hm))])

theorem spin_insert_outside {F : Config} {x : Site} {k : ℕ} (h : x∉cageSet k) :
    spinOn (insert x F) k=spinOn F k := by
  funext i
  unfold spinOn
  apply decide_eq_decide.mpr
  have he : embedded k i≠x := fun h'=>h (h' ▸ embedded_mem_cage k i)
  simp [he]

theorem spin_insert_one {F : Config} {x : Site} {k : ℕ} {v : V (width k)}
    (hv : embedded k v=x) (i : V (width k)) (hi : i≠v) :
    spinOn (insert x F) k i=spinOn F k i := by
  unfold spinOn
  apply decide_eq_decide.mpr
  have he : embedded k i≠x := fun h=>hi (embedded_injective k (h.trans hv.symm))
  simp [he]

theorem cage_insert_bound (F : Config) (x : Site) :
    |(∑' k, cageCost (insert x F) k)-(∑' k, cageCost F k)|≤5 := by
  classical
  have H := (cageCost_summable (insert x F)).hasSum.sub (cageCost_summable F).hasSum
  by_cases hx : OnCage x
  · obtain ⟨k,v,hk⟩ := hx
    have hzero (l : ℕ) (hl : l≠k) : cageCost (insert x F) l-cageCost F l=0 := by
      have hnot : x∉cageSet l := by
        rintro h
        obtain ⟨w,hw⟩ := mem_cage.mp h
        exact distinct_squares hl w v (hw.trans hk.symm)
      rw [cageCost,cageCost,spin_insert_outside hnot,sub_self]
    have hsum : (∑' l : ℕ, (cageCost (insert x F) l-cageCost F l)) =
        cageCost (insert x F) k-cageCost F k := tsum_eq_single k hzero
    rw [←H.tsum_eq,hsum,cageCost,cageCost]
    exact perimeter_one_site _ _ _ v (spin_insert_one hk)
  · have hzero (k : ℕ) : cageCost (insert x F) k-cageCost F k=0 := by
      have hnot : x∉cageSet k := fun h=>hx (Exists.intro k (mem_cage.mp h))
      rw [cageCost,cageCost,spin_insert_outside hnot,sub_self]
    rw [←H.tsum_eq]
    simp [hzero]

def neighbors (x : Site) : Config :=
  {(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)}

theorem neighbors_card (x : Site) : (neighbors x).card≤4 :=
  (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) _).trans
    ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _).trans (by norm_num)))

theorem adjacent_mem_neighbors {x y : Site} (h : gridAdjacent x y) : y∈neighbors x := by
  obtain ⟨x,a⟩ := x
  obtain ⟨y,b⟩ := y
  unfold gridAdjacent at h
  simp only [neighbors,mem_insert,mem_singleton,Prod.mk.injEq] at *
  omega

theorem coupling_symm (x y : Site) : extraCoupling x y=extraCoupling y x := by
  classical
  have hBond : Bond x y ↔ Bond y x := by
    simp only [Bond]
    exact exists_congr (fun k=>exists_congr (fun v=>or_comm))
  have hAdj : gridAdjacent x y ↔ gridAdjacent y x := ⟨gridAdjacent_symm,gridAdjacent_symm⟩
  simp only [extraCoupling,hBond,hAdj]

theorem coupling_row_bound (F : Config) (x : Site) : (∑ y∈F, extraCoupling x y)≤2 := by
  classical
  have heq : (∑ y∈F, extraCoupling x y) = ∑ y∈F∩neighbors x, extraCoupling x y := by
    symm
    apply sum_subset inter_subset_left
    intro y hy hn
    have h' : ¬gridAdjacent x y := fun h=>hn (mem_inter.mpr ⟨hy,adjacent_mem_neighbors h⟩)
    simp [extraCoupling,h']
  rw [heq]
  have he (y : Site) : extraCoupling x y≤(1/2:ℝ) := by unfold extraCoupling; split <;> norm_num
  have hb : (F∩neighbors x).card≤4 := (card_le_card inter_subset_right).trans (neighbors_card x)
  refine (sum_le_sum (fun y _=>he y)).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have hf : ((F∩neighbors x).card:ℝ)≤4 := by exact_mod_cast hb
  linarith

theorem energy_insert_bound (F : Config) (x : Site) (hx : x∉F) :
    |energy (insert x F)-energy F|≤10 := by
  classical
  have hC := cage_insert_bound F x
  have hExt : exterior x≤1 := by unfold exterior; split <;> norm_num
  have hZero : extraCoupling x x=0 := by
    have hn : ¬gridAdjacent x x := by unfold gridAdjacent; omega
    simp [extraCoupling,hn]
  have hRow := coupling_row_bound F x
  have hSym : (∑ y∈F, extraCoupling y x)=(∑ y∈F, extraCoupling x y) :=
    sum_congr rfl (fun y _=>coupling_symm y x)
  have hOuter :
      (∑ a∈insert x F,∑ b∈insert x F,extraCoupling a b) =
      2*(∑ y∈F,extraCoupling x y)+(∑ a∈F,∑ b∈F,extraCoupling a b) := by
    rw [sum_insert hx]
    simp_rw [sum_insert hx]
    rw [hZero,zero_add,sum_add_distrib,hSym]
    ring
  rw [energy,energy,sum_insert hx,hOuter]
  have he := abs_le.mp hC
  have hn := sum_nonneg (s:=F) (f:=extraCoupling x) (fun y _=>extra_nonneg x y)
  apply abs_le.mpr
  constructor <;> linarith [he.1,he.2,exterior_nonneg x]

theorem energy_single_bound (F : Config) (x : Site) :
    |energy (toggle {x} F)-energy F|≤10 := by
  by_cases hx : x∈F
  · have he : toggle {x} F=F.erase x := by
      ext y
      simp only [mem_toggle,mem_singleton,mem_erase]
      by_cases h : y=x
      · subst y; simp [hx]
      · simp [h,and_comm]
    rw [he,abs_sub_comm]
    have hh := energy_insert_bound (F.erase x) x (notMem_erase _ _)
    rwa [insert_erase hx] at hh
  · rw [toggle_single_insert hx]
    exact energy_insert_bound F x hx

theorem toggle_insert_one {D F : Config} {x : Site} (hx : x∉D) :
    toggle (insert x D) F = toggle {x} (toggle D F) := by
  ext y
  simp only [mem_toggle,mem_insert,mem_singleton]
  have he : y=x → y∉D := fun e=>e.symm ▸ hx
  tauto

theorem energy_flip_bound (D F : Config) :
    |energy (toggle D F)-energy F|≤10*(D.card:ℝ) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [toggle]
  | insert x D hx ih =>
    rw [toggle_insert_one hx]
    have h := energy_single_bound (toggle D F) x
    have hc : energy (toggle {x} (toggle D F))-energy F =
        (energy (toggle {x} (toggle D F))-energy (toggle D F))+
          (energy (toggle D F)-energy F) := by ring
    rw [hc]
    refine (abs_add_le _ _).trans ?_
    rw [card_insert_of_notMem hx]
    push_cast
    linarith

def flipDelta (D G : Config) : ℂ := ↑(energy G-energy (toggle D G))

theorem flipDelta_norm (D G : Config) : ‖flipDelta D G‖≤10*(D.card:ℝ) := by
  rw [flipDelta,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact energy_flip_bound D G

def localFlipGenerator (D : Config) : Op :=
  (diagonalOp (flipDelta D) (10*(D.card:ℝ)) (by positivity) (flipDelta_norm D)).comp (X D)

theorem localFlipGenerator_is_commutator (D : Config) {a b c : GNS}
    (hab : HGraph a b) (hc : HGraph (X D a) c) :
    localFlipGenerator D a=c-X D b := by
  apply lp.ext
  funext F
  change flipDelta D F*a (toggle D F)=c F-b (toggle D F)
  rw [hc F,hab (toggle D F)]
  change flipDelta D F*a (toggle D F)= (energy F:ℂ)*a (toggle D F)-(energy (toggle D F):ℂ)*a (toggle D F)
  push_cast [flipDelta]
  ring

#print axioms energy_flip_bound
#print axioms localFlipGenerator_is_commutator
end
end LocalSquares
