import NT.DynamicalSystems.SpatialUniversality.ReturnTower

namespace FeigenbaumSpatial

open Set Function

theorem tip_nonperiodic {a : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hF : MapsTo F (core a) (core a))
    (hR : ∀ x∈core a, F (F ((-a)*x))=(-a)*F x) (hzero : F 0=1)
    {k : ℕ} (hk : 0<k) :
    (F^[k]) 0≠0 := by
  intro hper
  have hp : IsPeriodicPt F k 0 := hper
  let r (n : ℕ) : Fin k := ⟨2^n%k,Nat.mod_lt _ hk⟩
  have hi : Function.Injective r := by
    intro m n he
    have hm : (F^[2^m]) 0=(-a)^m := by
      simpa only [mul_zero,hzero,mul_one] using
        scaled_returns ha ha' hF hR m (show (0:ℝ)∈core a from ⟨by linarith,by norm_num⟩)
    have hn : (F^[2^n]) 0=(-a)^n := by
      simpa only [mul_zero,hzero,mul_one] using
        scaled_returns ha ha' hF hR n (show (0:ℝ)∈core a from ⟨by linarith,by norm_num⟩)
    have he' : (2:ℕ)^m%k=2^n%k := congrArg Fin.val he
    have hv : (-a)^m=(-a)^n := calc
      _ = (F^[2^m]) 0 := hm.symm
      _ = (F^[(2:ℕ)^m%k]) 0 := (hp.iterate_mod_apply _).symm
      _ = (F^[(2:ℕ)^n%k]) 0 := by rw [he']
      _ = (F^[2^n]) 0 := hp.iterate_mod_apply _
      _ = _ := hn
    have hAbs := congrArg abs hv
    simp only [abs_pow,abs_neg,abs_of_pos ha] at hAbs
    exact pow_right_injective₀ ha (by linarith : a≠1) hAbs
  letI : Finite ℕ := Finite.of_injective r hi
  exact not_finite ℕ

/-- A flat dyadic return to the tip cannot have visited the tip earlier:
any earlier visit would make the tip periodic, contradicting the
distinct exact dyadic values of its own orbit. -/
theorem quadratic_core_first_hit
    {a q : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    (hF : MapsTo F (core a) (core a)) (n : ℕ)
    (hreturn : (F^[2^n]) (((-a)^n)*q)=0) :
    ∀ j<2^n, (F^[j]) (((-a)^n)*q)≠0 := by
  have hzero : F 0=1 := by rw [htip 0 ⟨by linarith,ha.le⟩]; simp
  have hall := fun x hx => first_return_identity ha ha' htip hscale (x:=x) hx
  intro j hj he
  apply tip_nonperiodic ha ha' hF hall hzero (k:=2^n-j) (by omega)
  calc
    (F^[2^n-j]) 0 = (F^[2^n-j]) ((F^[j]) (((-a)^n)*q)) := congrArg _ he.symm
    _ = (F^[2^n-j+j]) (((-a)^n)*q) := (Function.iterate_add_apply F _ _ _).symm
    _ = 0 := by rwa [Nat.sub_add_cancel hj.le]

#print axioms quadratic_core_first_hit

end FeigenbaumSpatial
