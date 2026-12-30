module

public import Witness.QuadSplitPGroup

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap

namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : Type} [Field K]

/-- An alternating bilinear form on a finite-dimensional vector space has even
rank. -/
theorem finrank_range_even_of_alt {U : Type} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (β : LinearMap.BilinForm K U) (hβ : ∀ x, β x x = 0) :
    ∃ k, Module.finrank K (LinearMap.range β) = 2 * k := by
  classical
  have hP : ∀ n, ∀ {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n → ∀ (β : LinearMap.BilinForm K V),
        (∀ x, β x x = 0) → ∃ k, Module.finrank K (LinearMap.range β) = 2 * k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ _ _ hV β hβ
      by_cases hzero : β = 0
      · refine ⟨0, ?_⟩
        rw [hzero, LinearMap.range_zero]
        exact Submodule.finrank_eq_zero.mpr rfl
      · have hsym : ∀ a b : V, β a b + β b a = 0 := by
          intro a b
          have h := hβ (a + b)
          rw [map_add β a b] at h
          simp only [LinearMap.add_apply, map_add, hβ a, hβ b, zero_add, add_zero] at h
          exact (add_comm ((β a) b) ((β b) a)).trans h
        have hex : ∃ x, β x ≠ 0 := by
          by_contra h
          push Not at h
          exact hzero (LinearMap.ext fun x => LinearMap.ext fun y => by
            simpa using congrArg (fun f : V →ₗ[K] K => f y) (h x))
        obtain ⟨x, hx⟩ := hex
        have hex2 : ∃ y, β x y ≠ 0 := by
          by_contra h
          push Not at h
          exact hx (LinearMap.ext h)
        obtain ⟨y, hy⟩ := hex2
        have hxy : β y x = - ((β x) y) := by
          have h1 := hsym x y
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact h1
        have hli : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
          intro a b hab
          have e1 : β x (a • x + b • y) = 0 := by rw [hab]; simp
          simp only [map_add, map_smul, hβ x, smul_eq_mul, mul_zero, zero_add] at e1
          have hb : b = 0 := (mul_eq_zero.mp e1).resolve_right hy
          have e2 : β y (a • x + b • y) = 0 := by rw [hab]; simp
          rw [hb] at e2
          simp only [map_add, map_smul, hβ y, smul_zero, zero_smul, zero_add, add_zero,
            smul_eq_mul, mul_zero] at e2
          rw [hxy] at e2
          have ha : a = 0 := (mul_eq_zero.mp e2).resolve_right (neg_ne_zero.mpr hy)
          exact ⟨ha, hb⟩
        let f : K × K →ₗ[K] V :=
          { toFun := fun p => p.1 • x + p.2 • y
            map_add' := fun p q => by
              simp [add_smul, add_assoc, add_left_comm, add_comm]
            map_smul' := fun c p => by
              simp [smul_add, smul_smul, mul_comm] }
        have hf : Function.Injective f := by
          intro p q hpq
          have h0 : f (p - q) = 0 := by rw [map_sub, hpq, sub_self]
          have hsub : (p - q).1 • x + (p - q).2 • y = 0 := by simpa [f] using h0
          obtain ⟨h1, h2⟩ := hli (p - q).1 (p - q).2 hsub
          exact sub_eq_zero.mp (Prod.ext h1 h2)
        let H : Submodule K V := LinearMap.range f
        have hxH : x ∈ H := ⟨(1, 0), by simp [f]⟩
        have hyH : y ∈ H := ⟨(0, 1), by simp [f]⟩
        have hHmem : ∀ a b : K, a • x + b • y ∈ H := fun a b => ⟨(a, b), rfl⟩
        have hHfin : Module.finrank K H = 2 := by
          have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
          have h1 := LinearMap.finrank_range_add_finrank_ker f
          rw [hker, Submodule.finrank_eq_zero.mpr rfl, add_zero] at h1
          have h2 : Module.finrank K (K × K) = 2 := by
            simp [Module.finrank_prod]
          show Module.finrank K (LinearMap.range f) = 2
          exact h1.trans h2
        let W : Submodule K V :=
          { carrier := {u : V | β x u = 0 ∧ β y u = 0}
            zero_mem' := by simp
            add_mem' := by intro a b ha hb; simp [map_add, ha.1, hb.1, ha.2, hb.2]
            smul_mem' := by intro c a ha; simp [ha.1, ha.2] }
        have hHorthW : ∀ h ∈ H, ∀ w ∈ W, β h w = 0 ∧ β w h = 0 := by
          intro h hh w hw
          obtain ⟨p, hp⟩ := hh
          have hh' : h = p.1 • x + p.2 • y := hp.symm
          have h1 : β h w = 0 := by
            rw [hh']
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              hw.1, hw.2, smul_zero, add_zero]
          have hs := hsym w h
          rw [h1, add_zero] at hs
          exact ⟨h1, hs⟩
        have hcompl : IsCompl H W := by
          constructor
          · rw [disjoint_iff]
            apply le_bot_iff.mp
            intro u hu
            obtain ⟨huH, huW⟩ := Submodule.mem_inf.mp hu
            obtain ⟨p, hp⟩ := huH
            have hu' : u = p.1 • x + p.2 • y := hp.symm
            have e1 : β x u = 0 := huW.1
            rw [hu'] at e1
            simp only [map_add, map_smul, hβ, smul_zero, zero_add, add_zero,
              smul_eq_mul, mul_zero] at e1
            have hp2 : p.2 = 0 := (mul_eq_zero.mp e1).resolve_right hy
            have e2 : β y u = 0 := huW.2
            rw [hu', hp2] at e2
            simp only [map_add, map_smul, hβ, smul_zero, zero_smul, zero_add, add_zero,
              map_zero, smul_eq_mul, mul_zero] at e2
            rw [hxy] at e2
            have hp1 : p.1 = 0 := (mul_eq_zero.mp e2).resolve_right (neg_ne_zero.mpr hy)
            rw [Submodule.mem_bot]
            rw [hu', hp1, hp2]
            simp
          · rw [codisjoint_iff]
            apply eq_top_iff.mpr
            intro u _
            let a : K := -((β y) u) / ((β x) y)
            let b : K := ((β x) u) / ((β x) y)
            have haeq : a * (-((β x) y)) = (β y) u := by
              dsimp only [a]
              field_simp
            have hbeq : b * ((β x) y) = (β x) u := by
              dsimp only [b]
              field_simp
            have hw : u - (a • x + b • y) ∈ W := by
              constructor
              · have hstep : β x (u - (a • x + b • y))
                    = β x u - (a * β x x + b * β x y) := by
                  simp [map_sub, map_add, map_smul, smul_eq_mul, mul_comm]
                rw [hstep, hβ x, mul_zero, zero_add]
                rw [hbeq]
                exact sub_self _
              · have hstep : β y (u - (a • x + b • y))
                    = β y u - (a * β y x + b * β y y) := by
                  simp [map_sub, map_add, map_smul, smul_eq_mul, mul_comm]
                rw [hstep, hβ y, mul_zero, add_zero, hxy]
                rw [haeq]
                exact sub_self _
            refine Submodule.mem_sup.mpr ⟨a • x + b • y, ?_,
              u - (a • x + b • y), hw, ?_⟩
            · exact H.add_mem (H.smul_mem a hxH) (H.smul_mem b hyH)
            · abel
        have hVdim : Module.finrank K V = 2 + Module.finrank K W := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq H W
          have hinf : H ⊓ W = ⊥ := disjoint_iff.mp hcompl.disjoint
          rw [hcompl.sup_eq_top, finrank_top, hinf, Submodule.finrank_eq_zero.mpr rfl,
            hHfin] at hsup
          rw [add_zero] at hsup
          exact hsup
        have hWfin : Module.finrank K W = n - 2 := by
          have hh := hVdim
          rw [hV] at hh
          omega
        have hWlt : Module.finrank K W < n := by
          have hh := hVdim
          rw [hV] at hh
          omega
        let βW : LinearMap.BilinForm K W :=
          LinearMap.mk₂ K (fun u v : W => β u.val v.val)
            (fun a b c => by simp [map_add])
            (fun c a b => by simp)
            (fun a b c => by simp [map_add])
            (fun c a b => by simp)
        have hβW : ∀ w : W, βW w w = 0 := fun w => by
          simpa [βW] using hβ (w : V)
        have hkerfin : Module.finrank K (LinearMap.ker βW) =
            Module.finrank K (LinearMap.ker β) := by
          let φ : LinearMap.ker βW →ₗ[K] LinearMap.ker β :=
            { toFun := fun w =>
                ⟨(w.1 : V), by
                  rw [LinearMap.mem_ker]
                  apply LinearMap.ext
                  intro y
                  obtain ⟨h, hh, w', hw', hy⟩ := Submodule.mem_sup.mp
                    (show y ∈ H ⊔ W from by rw [hcompl.sup_eq_top]; simp)
                  have hwh : β (w.1 : V) h = 0 :=
                    (hHorthW h hh (w.1 : V) w.1.2).2
                  have hww : β (w.1 : V) w' = 0 := by
                    have hw0 : βW w.1 = 0 := w.2
                    have h0 := congrArg (fun g : W →ₗ[K] K => g ⟨w', hw'⟩) hw0
                    exact h0
                  rw [← hy, map_add, hwh, hww]
                  simp⟩
              map_add' := fun a b => by
                apply Subtype.ext
                rfl
              map_smul' := fun c a => by
                apply Subtype.ext
                rfl }
          have hinj : Function.Injective φ := by
            intro a b hab
            have h1 : (a.1 : V) = (b.1 : V) :=
              congrArg (fun z : LinearMap.ker β => (z.1 : V)) hab
            exact Subtype.ext (Subtype.ext h1)
          have hsurj : Function.Surjective φ := by
            intro z
            obtain ⟨h, hh, w, hw, hzw⟩ := Submodule.mem_sup.mp
              (show (z.1 : V) ∈ H ⊔ W from by rw [hcompl.sup_eq_top]; simp)
            obtain ⟨p, hp⟩ := hh
            have hh' : h = p.1 • x + p.2 • y := hp.symm
            have hz0 : β (z.1 : V) = 0 := z.2
            have hpar1 : p.1 = 0 := by
              have e1 : β (z.1 : V) y = 0 := by rw [hz0]; simp
              have hzw' : β (z.1 : V) y = β h y + β w y := by
                rw [← hzw, map_add, LinearMap.add_apply]
              have hwy : β w y = 0 := (hHorthW y hyH w hw).2
              have hhy : β h y = 0 := by
                rw [hzw'] at e1
                rw [hwy, add_zero] at e1
                exact e1
              rw [hh'] at hhy
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ,
                smul_zero, zero_add, add_zero, smul_eq_mul, mul_zero] at hhy
              exact (mul_eq_zero.mp hhy).resolve_right hy
            have hpar2 : p.2 = 0 := by
              have e1 : β (z.1 : V) x = 0 := by rw [hz0]; simp
              have hzw' : β (z.1 : V) x = β h x + β w x := by
                rw [← hzw, map_add, LinearMap.add_apply]
              have hwx : β w x = 0 := (hHorthW x hxH w hw).2
              have hhx : β h x = 0 := by
                rw [hzw'] at e1
                rw [hwx, add_zero] at e1
                exact e1
              rw [hh'] at hhx
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hβ,
                smul_zero, zero_add, add_zero, smul_eq_mul, mul_zero] at hhx
              rw [hxy] at hhx
              exact (mul_eq_zero.mp hhx).resolve_right (neg_ne_zero.mpr hy)
            have hh0 : h = 0 := by
              rw [hh', hpar1, hpar2]
              simp
            have hz_eq : (z.1 : V) = w := by
              rw [← hzw, hh0, zero_add]
            let wW : W := ⟨w, hw⟩
            have hwker : wW ∈ LinearMap.ker βW := by
              rw [LinearMap.mem_ker]
              apply LinearMap.ext
              intro w'
              have h1 : β (z.1 : V) (w' : V) = 0 := by rw [hz0]; simp
              rw [hz_eq] at h1
              simpa [βW, wW] using h1
            refine ⟨⟨wW, hwker⟩, ?_⟩
            apply Subtype.ext
            change (w : V) = (z.1 : V)
            exact hz_eq.symm
          exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq
        obtain ⟨k, hk⟩ := ih (Module.finrank K W) hWlt (V := W) rfl βW hβW
        have hr := LinearMap.finrank_range_add_finrank_ker β
        have hrW := LinearMap.finrank_range_add_finrank_ker βW
        have hfr : Module.finrank K (LinearMap.range β) =
            Module.finrank K (LinearMap.range βW) + 2 := by omega
        refine ⟨k + 1, ?_⟩
        rw [hfr, hk]
        ring
  exact hP (Module.finrank K U) (V := U) rfl β hβ

#print axioms finrank_range_even_of_alt

end
end HS.AlmostSimple.Quadratic
