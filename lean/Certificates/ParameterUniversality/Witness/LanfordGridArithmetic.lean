import Witness.LanfordForwardEnclosure

namespace FeigenbaumTangency
open Polynomial
open scoped Polynomial BigOperators

namespace LanfordGrid

/-- The frozen numerical replay uses signed numerators over this grid. -/
def unit : ℤ := 10^72

theorem unit_pos : 0 < unit := by decide

abbrev Row := List ℤ

def tabulate (n : ℕ) (f : ℕ → ℤ) : Row := (List.range n).map f

@[simp] theorem length_tabulate (n : ℕ) (f : ℕ → ℤ) : (tabulate n f).length=n := by
  simp [tabulate]

theorem getD_tabulate (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (tabulate n f).getD i 0=if i < n then f i else 0 := by
  by_cases h : i < n
  · have hi : i < ((List.range n).map f).length := by simpa using h
    unfold tabulate
    rw [List.getD_eq_getElem _ _ hi,List.getElem_map,List.getElem_range,if_pos h]
  · have hi : (tabulate n f).length ≤ i := by simpa only [length_tabulate] using le_of_not_gt h
    rw [List.getD_eq_default _ _ hi,if_neg h]

noncomputable def coeffs (p : Row) (s : ℤ) : WienerCoeffs :=
  lanfordRatWiener (lanfordListPolynomial (p.map (fun n : ℤ => (n:ℚ)/(s:ℚ))))

@[simp] theorem coeffs_apply (p : Row) (s : ℤ) (n : ℕ) :
    coeffs p s n=(p.getD n 0:ℝ)/(s:ℝ) := by
  unfold coeffs
  rw [lanfordRatWiener_apply,lanfordListPolynomial_coeff]
  have h := List.getD_map (n:=n) p (0:ℤ) (fun a => (a:ℚ)/(s:ℚ))
  simp only [Int.cast_zero,zero_div] at h
  rw [h,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]

def mass (p : Row) : ℤ := (p.map abs).sum

theorem mass_nonneg (p : Row) : 0 ≤ mass p := by
  unfold mass
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x,_,rfl⟩; exact abs_nonneg x)

theorem mass_eq_range (p : Row) :
    mass p=∑ n∈Finset.range p.length, |p.getD n 0| := by
  induction p with
  | nil => simp [mass]
  | cons a p ih =>
    rw [mass,List.map_cons,List.sum_cons,show (a::p).length=p.length+1 from rfl,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ]
    rw [←ih,add_comm (mass p)]
    rfl

theorem norm_coeffs (p : Row) {s : ℤ} (hs : 0 < s) :
    ‖coeffs p s‖=(mass p:ℝ)/(s:ℝ) := by
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  rw [wiener_norm_eq,tsum_eq_sum (s:=Finset.range p.length),mass_eq_range,Int.cast_sum,
    Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro n _
    rw [coeffs_apply,abs_div,abs_of_pos hs',Int.cast_abs]
  · intro n hn
    rw [coeffs_apply,List.getD_eq_default _ _ (by simpa using hn),Int.cast_zero,zero_div,abs_zero]

/-- Exact integer convolution, before truncating or rounding. -/
def conv (p q : Row) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map (fun j => p.getD j 0*q.getD (n-j) 0)).sum

def mulRaw (p q : Row) : Row := tabulate (p.length+q.length) (conv p q)

theorem getD_mulRaw (p q : Row) (n : ℕ) :
    (mulRaw p q).getD n 0=conv p q n := by
  rw [mulRaw,getD_tabulate]
  split
  · rfl
  · rename_i hn
    symm
    unfold conv
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨j,hj,rfl⟩
    have hj' : j ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hj)
    by_cases hp : p.length ≤ j
    · rw [List.getD_eq_default _ _ hp,zero_mul]
    · have hq : q.length ≤ n-j := by omega
      rw [List.getD_eq_default _ _ hq,mul_zero]

theorem coeffs_mulRaw (p q : Row) (s t : ℤ) :
    coeffs (mulRaw p q) (s*t)=wienerMul (coeffs p s) (coeffs q t) := by
  apply lp.ext
  funext n
  rw [coeffs_apply,getD_mulRaw,wienerMul_apply,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold conv
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeffs_apply,coeffs_apply,Int.cast_mul,Int.cast_mul,div_mul_div_comm]

def addRaw (p q : Row) : Row :=
  tabulate (max p.length q.length) (fun n => p.getD n 0+q.getD n 0)

def subRaw (p q : Row) : Row :=
  tabulate (max p.length q.length) (fun n => p.getD n 0-q.getD n 0)

def scaleRaw (k : ℤ) (p : Row) : Row := p.map (k*·)

theorem getD_addRaw (p q : Row) (n : ℕ) :
    (addRaw p q).getD n 0=p.getD n 0+q.getD n 0 := by
  rw [addRaw,getD_tabulate]
  split
  · rfl
  · rename_i hn
    have h := le_of_not_gt hn
    rw [List.getD_eq_default _ _ ((le_max_left _ _).trans h),
      List.getD_eq_default _ _ ((le_max_right _ _).trans h),add_zero]

theorem getD_subRaw (p q : Row) (n : ℕ) :
    (subRaw p q).getD n 0=p.getD n 0-q.getD n 0 := by
  rw [subRaw,getD_tabulate]
  split
  · rfl
  · rename_i hn
    have h := le_of_not_gt hn
    rw [List.getD_eq_default _ _ ((le_max_left _ _).trans h),
      List.getD_eq_default _ _ ((le_max_right _ _).trans h),sub_zero]

@[simp] theorem getD_scaleRaw (k : ℤ) (p : Row) (n : ℕ) :
    (scaleRaw k p).getD n 0=k*p.getD n 0 := by
  have h := List.getD_map (n:=n) p (0:ℤ) (k*·)
  simpa only [mul_zero] using h

theorem coeffs_addRaw (p q : Row) (s : ℤ) :
    coeffs (addRaw p q) s=coeffs p s+coeffs q s := by
  apply lp.ext
  funext n
  rw [lp.coeFn_add,Pi.add_apply,coeffs_apply,coeffs_apply,coeffs_apply,getD_addRaw,
    Int.cast_add,add_div]

theorem coeffs_subRaw (p q : Row) (s : ℤ) :
    coeffs (subRaw p q) s=coeffs p s-coeffs q s := by
  apply lp.ext
  funext n
  rw [lp.coeFn_sub,Pi.sub_apply,coeffs_apply,coeffs_apply,coeffs_apply,getD_subRaw,
    Int.cast_sub,sub_div]

theorem coeffs_rescale (p : Row) {s t : ℤ} (ht : 0 < t) :
    coeffs (scaleRaw t p) (s*t)=coeffs p s := by
  apply lp.ext
  funext n
  rw [coeffs_apply,coeffs_apply,getD_scaleRaw,Int.cast_mul,Int.cast_mul,mul_comm (t:ℝ),
    mul_div_mul_right _ _ (by exact_mod_cast ht.ne')]

/-- Round onto the replay grid, retaining the indicated number of coefficients. -/
def round (n : ℕ) (d : ℤ) (p : Row) : Row :=
  tabulate n (fun i => p.getD i 0 / d)

def distanceNumerator (p q : Row) (d : ℤ) : ℤ := mass (subRaw p (scaleRaw d q))

theorem norm_sub_round (p q : Row) {d : ℤ} (hd : 0 < d) :
    ‖coeffs p (unit*d)-coeffs q unit‖=
      (distanceNumerator p q d:ℝ)/((unit:ℝ)*(d:ℝ)) := by
  rw [←coeffs_rescale q hd,←coeffs_subRaw,norm_coeffs _ (mul_pos unit_pos hd),Int.cast_mul]
  rfl

theorem abs_const (z : ℤ) :
    coeffs [z] unit=wienerConst ((z:ℝ)/(unit:ℝ)) := by
  apply lp.ext
  funext n
  rw [coeffs_apply,wienerConst,wienerMonomial_apply]
  cases n with
  | zero => simp
  | succ n => simp

theorem coeffs_scale_fraction (p : Row) (k d : ℤ) :
    coeffs (scaleRaw k p) (unit*d)=((k:ℝ)/(d:ℝ)) • coeffs p unit := by
  apply lp.ext
  funext n
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,coeffs_apply,coeffs_apply,getD_scaleRaw,
    Int.cast_mul,Int.cast_mul,div_mul_div_comm,mul_comm (d:ℝ)]

/-- Conservative upper rounding of an integer quotient, including at an
exact grid point. This gives a positive one-unit slack in the computation. -/
def quotientUpper (a b : ℤ) : ℤ := a/b+1

theorem quotientUpper_sound (a b : ℤ) (hb : 0 < b) :
    (a:ℝ)/(b:ℝ)≤(quotientUpper a b:ℝ) := by
  have h : a≤(a/b+1)*b := by
    rw [show (a/b+1)*b=a/b*b+b by ring]
    calc
      a = a/b*b+a%b := by rw [add_comm,Int.emod_add_ediv_mul]
      _ ≤ a/b*b+b := add_le_add le_rfl (Int.emod_lt_of_pos a hb).le
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  push_cast [quotientUpper]
  exact_mod_cast h

/-- A finite center with an absolute Wiener error, in grid units. -/
structure Ball where
  center : Row
  radius : ℤ
  deriving DecidableEq

noncomputable def Ball.rep (b : Ball) : WienerCoeffs := coeffs b.center unit

def Ball.Encloses (b : Ball) (u : WienerCoeffs) : Prop :=
  ‖u-b.rep‖≤(b.radius:ℝ)/(unit:ℝ)

def Ball.exact (p : Row) : Ball := ⟨p,0⟩

theorem Ball.exact_sound (p : Row) : (Ball.exact p).Encloses (coeffs p unit) := by
  simp [Ball.Encloses,Ball.rep,Ball.exact]

theorem Ball.radius_nonneg {b : Ball} {u : WienerCoeffs} (h : b.Encloses u) : 0≤b.radius := by
  have h₀ := (norm_nonneg (u-b.rep)).trans h
  have hS : 0<(unit:ℝ) := by exact_mod_cast unit_pos
  have hh := (le_div_iff₀ hS).mp h₀
  rw [zero_mul] at hh
  exact_mod_cast hh

theorem Ball.normUpper {b : Ball} {u : WienerCoeffs} (h : b.Encloses u) :
    ‖u‖≤((mass b.center+b.radius:ℤ):ℝ)/(unit:ℝ) := by
  have hh := norm_add_le (u-b.rep) b.rep
  rw [sub_add_cancel] at hh
  rw [Int.cast_add,add_div]
  have hCenter : ‖b.rep‖=(mass b.center:ℝ)/(unit:ℝ) := norm_coeffs _ unit_pos
  rw [hCenter] at hh
  exact hh.trans ((add_le_add h le_rfl).trans_eq (add_comm _ _))

def Ball.add (a b : Ball) : Ball := ⟨addRaw a.center b.center,a.radius+b.radius⟩

theorem Ball.add_sound {a b : Ball} {u v : WienerCoeffs}
    (hu : a.Encloses u) (hv : b.Encloses v) : (a.add b).Encloses (u+v) := by
  change ‖u+v-coeffs (addRaw a.center b.center) unit‖≤_
  rw [coeffs_addRaw,show u+v-(coeffs a.center unit+coeffs b.center unit)=
    (u-coeffs a.center unit)+(v-coeffs b.center unit) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hu hv).trans_eq (by simp [Ball.add,add_div]))

def Ball.mul (cap : ℕ) (a b : Ball) : Ball :=
  let raw := mulRaw a.center b.center
  let rounded := round cap unit raw
  ⟨rounded, quotientUpper (distanceNumerator raw rounded unit+
    mass a.center*b.radius+a.radius*mass b.center+a.radius*b.radius) unit⟩

theorem Ball.mul_sound (cap : ℕ) {a b : Ball} {u v : WienerCoeffs}
    (hu : a.Encloses u) (hv : b.Encloses v) : (a.mul cap b).Encloses (wienerMul u v) := by
  let raw := mulRaw a.center b.center
  let q := round cap unit raw
  let D := distanceNumerator raw q unit
  let S := (unit:ℝ)
  let A := (mass a.center:ℝ)
  let B := (mass b.center:ℝ)
  let ra := (a.radius:ℝ)
  let rb := (b.radius:ℝ)
  have hS : 0<S := by dsimp only [S]; exact_mod_cast unit_pos
  have ha : LanfordVariation u a.rep (A/S) (ra/S) := ⟨(norm_coeffs _ unit_pos).le,hu⟩
  have hb : LanfordVariation v b.rep (B/S) (rb/S) := ⟨(norm_coeffs _ unit_pos).le,hv⟩
  have hRaw : coeffs raw (unit*unit)=wienerMul a.rep b.rep := coeffs_mulRaw _ _ _ _
  have hRounded : ‖wienerMul a.rep b.rep-coeffs q unit‖=(D:ℝ)/(S*S) := by
    rw [←hRaw]
    exact norm_sub_round _ _ unit_pos
  have he := (ha.cauchy_mul hb).dn
  have hh := norm_add_le (wienerMul u v-wienerMul a.rep b.rep)
    (wienerMul a.rep b.rep-coeffs q unit)
  rw [sub_add_sub_cancel,hRounded] at hh
  change ‖wienerMul u v-coeffs q unit‖≤
    (quotientUpper (D+mass a.center*b.radius+a.radius*mass b.center+a.radius*b.radius) unit:ℝ)/S
  refine hh.trans ((add_le_add he le_rfl).trans ?_)
  have hBudget := div_le_div_of_nonneg_right
    (quotientUpper_sound (D+mass a.center*b.radius+a.radius*mass b.center+a.radius*b.radius) unit unit_pos)
    hS.le
  convert hBudget using 1
  push_cast
  change A/S*(rb/S)+ra/S*(B/S)+ra/S*(rb/S)+(D:ℝ)/(S*S)=
    (((D:ℝ)+A*rb+ra*B+ra*rb)/S)/S
  ring

def Ball.scale (cap : ℕ) (k d : ℤ) (a : Ball) : Ball :=
  let raw := scaleRaw k a.center
  let rounded := round cap d raw
  ⟨rounded,quotientUpper (distanceNumerator raw rounded d+|k| *a.radius) d⟩

theorem Ball.scale_sound (cap : ℕ) (k : ℤ) {d : ℤ} (hd : 0 < d)
    {a : Ball} {u : WienerCoeffs} (hu : a.Encloses u) :
    (a.scale cap k d).Encloses (((k:ℝ)/(d:ℝ)) • u) := by
  let raw := scaleRaw k a.center
  let q := round cap d raw
  let D := distanceNumerator raw q d
  let S := (unit:ℝ)
  let f := (k:ℝ)/(d:ℝ)
  have hS : 0<S := by dsimp only [S]; exact_mod_cast unit_pos
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hRaw : coeffs raw (unit*d)=f • a.rep := coeffs_scale_fraction _ _ _
  have hRounded : ‖f • a.rep-coeffs q unit‖=(D:ℝ)/(S*(d:ℝ)) := by
    rw [←hRaw]
    exact norm_sub_round _ _ hd
  have hh := norm_add_le (f • u-f • a.rep) (f • a.rep-coeffs q unit)
  rw [sub_add_sub_cancel,←smul_sub,norm_smul,Real.norm_eq_abs,hRounded] at hh
  change ‖f • u-coeffs q unit‖≤(quotientUpper (D+|k| *a.radius) d:ℝ)/S
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg f)) le_rfl).trans ?_)
  have hBudget := div_le_div_of_nonneg_right
    (quotientUpper_sound (D+|k| *a.radius) d hd) hS.le
  convert hBudget using 1
  push_cast
  change |(k:ℝ)/(d:ℝ)| *((a.radius:ℝ)/S)+(D:ℝ)/(S*(d:ℝ)) =
    (((D:ℝ)+|(k:ℝ)| *(a.radius:ℝ))/(d:ℝ))/S
  rw [abs_div,abs_of_pos hd']
  ring

theorem coeffs_tail (p : Row) (s : ℤ) :
    coeffs p.tail s=wienerTail (coeffs p s) := by
  apply lp.ext
  funext n
  rw [wienerTail_apply,coeffs_apply,coeffs_apply]
  cases p <;> rfl

theorem coeffs_scaleRaw (p : Row) (k s : ℤ) :
    coeffs (scaleRaw k p) s=(k:ℝ) • coeffs p s := by
  apply lp.ext
  funext n
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,coeffs_apply,coeffs_apply,getD_scaleRaw,
    Int.cast_mul,mul_div_assoc]

theorem coeffs_nil (s : ℤ) : coeffs [] s=0 := by
  apply lp.ext
  funext n
  change coeffs [] s n=(0:ℝ)
  simp

theorem wienerComp_coeffs_cons (z : ℤ) (p : Row) (v : WienerCoeffs) (hv : ‖v‖≤1) :
    wienerComp (coeffs (z::p) unit) v=
      wienerConst ((z:ℝ)/(unit:ℝ))+wienerMul (wienerComp (coeffs p unit) v) v := by
  have hTerms := (wienerComp_terms_norm_summable (coeffs (z::p) unit) v hv).of_norm
  have hTail := (wienerComp_terms_norm_summable (coeffs p unit) v hv).of_norm
  unfold wienerComp
  rw [hTerms.tsum_eq_zero_add]
  have h₀ : coeffs (z::p) unit 0 • wienerPow v 0=wienerConst ((z:ℝ)/(unit:ℝ)) := by
    rw [coeffs_apply,List.getD_cons_zero]
    simp [wienerPow,wienerConst,wienerMonomial_smul]
  rw [h₀]
  congr 1
  change _ = (wienerMulCLM.flip v) (∑' n, coeffs p unit n • wienerPow v n)
  rw [(wienerMulCLM.flip v).map_tsum hTail]
  apply tsum_congr
  intro n
  change _ = wienerMul (coeffs p unit n • wienerPow v n) v
  rw [wienerMul_smul_left,coeffs_apply,coeffs_apply,List.getD_cons_succ,wienerPow]

def Ball.horner (cap : ℕ) (x : Ball) : Row → Ball
  | [] => Ball.exact []
  | z::p => (Ball.exact [z]).add (mul cap (horner cap x p) x)

/-- Continue a Horner evaluation from an existing suffix result.
Numerical replay uses short blocks so kernel reduction stays bounded. -/
def Ball.hornerFrom (cap : ℕ) (x : Ball) : Row → Ball → Ball
  | [], y => y
  | z::p, y => (Ball.exact [z]).add (mul cap (hornerFrom cap x p y) x)

theorem Ball.horner_append (cap : ℕ) (x : Ball) (p q : Row) :
    horner cap x (p++q)=hornerFrom cap x p (horner cap x q) := by
  induction p with
  | nil => rfl
  | cons z p ih => simp only [List.cons_append,horner,hornerFrom,ih]

theorem Ball.horner_sound (cap : ℕ) {x : Ball} {v : WienerCoeffs}
    (hx : x.Encloses v) (hv : ‖v‖≤1) (p : Row) :
    (horner cap x p).Encloses (wienerComp (coeffs p unit) v) := by
  induction p with
  | nil => simpa only [horner,coeffs_nil,wienerComp_zero_outer] using exact_sound []
  | cons z p ih =>
      rw [wienerComp_coeffs_cons z p v hv,horner,←abs_const z]
      exact add_sound (exact_sound [z]) (mul_sound cap ih hx)

/-- Round the descending synthetic quotient, then test its whole recurrence. -/
def divideCenter (p : Row) : Row :=
  p.tail.foldr (fun a q => (2*(a-q.headD 0)/5)::q) []

def divideResidual (p q : Row) : Row :=
  subRaw (scaleRaw 2 (subRaw p.tail q.tail)) (scaleRaw 5 q)

def Ball.divide (a : Ball) : Ball :=
  let q := divideCenter a.center
  ⟨q,quotientUpper (mass (divideResidual a.center q)+2*a.radius) 3⟩

theorem divideCenter_sound (p q : Row) :
    ‖lanfordWienerDivide (coeffs p unit)-coeffs q unit‖≤
      (mass (divideResidual p q):ℝ)/(3*(unit:ℝ)) := by
  let P := coeffs p unit
  let Q := coeffs q unit
  let E := lanfordWienerDivide P-Q
  let R := coeffs (divideResidual p q) unit
  have hR : R=(2:ℝ) • (wienerTail P-wienerTail Q)-(5:ℝ) • Q := by
    dsimp only [R,divideResidual]
    rw [coeffs_subRaw,coeffs_scaleRaw,coeffs_scaleRaw,coeffs_subRaw,coeffs_tail,coeffs_tail]
    norm_num [P,Q]
  have he : E=((1:ℝ)/5) • R-((2:ℝ)/5) • wienerTailCLM E := by
    change lanfordWienerDivide P-Q=_
    conv_lhs => rw [lanfordWienerDivide_recurrence P]
    rw [hR,show E=lanfordWienerDivide P-Q from rfl,map_sub,wienerTailCLM_apply,wienerTailCLM_apply]
    module
  have hb := norm_sub_le (((1:ℝ)/5) • R) (((2:ℝ)/5) • wienerTailCLM E)
  rw [←he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/5),abs_of_nonneg (by norm_num : (0:ℝ)≤2/5),
    wienerTailCLM_apply] at hb
  have hn : ‖R‖=(mass (divideResidual p q):ℝ)/(unit:ℝ) := norm_coeffs _ unit_pos
  change ‖E‖≤_
  rw [show (mass (divideResidual p q):ℝ)/(3*(unit:ℝ))=‖R‖/3 by rw [hn]; ring]
  linarith only [hb,wienerTail_norm_le E]

theorem Ball.divide_sound {a : Ball} {u : WienerCoeffs} (h : a.Encloses u) :
    a.divide.Encloses (lanfordWienerDivide u) := by
  let q := divideCenter a.center
  let D := mass (divideResidual a.center q)
  let S := (unit:ℝ)
  have hS : 0<S := by dsimp only [S]; exact_mod_cast unit_pos
  have h₀ : ‖lanfordWienerDivide u-lanfordWienerDivide a.rep‖≤
      ((2:ℝ)/3)*((a.radius:ℝ)/S) := by
    rw [←lanfordWienerDivideCLM_apply u,←lanfordWienerDivideCLM_apply a.rep,←map_sub,
      lanfordWienerDivideCLM_apply]
    exact (lanfordWienerDivide_norm _).trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have h₁ := divideCenter_sound a.center q
  have hh := norm_add_le (lanfordWienerDivide u-lanfordWienerDivide a.rep)
    (lanfordWienerDivide a.rep-coeffs q unit)
  rw [sub_add_sub_cancel] at hh
  change ‖lanfordWienerDivide u-coeffs q unit‖≤(quotientUpper (D+2*a.radius) 3:ℝ)/S
  refine hh.trans ((add_le_add h₀ h₁).trans ?_)
  have hBudget := div_le_div_of_nonneg_right
    (quotientUpper_sound (D+2*a.radius) 3 (by decide)) hS.le
  convert hBudget using 1
  push_cast
  change ((2:ℝ)/3)*((a.radius:ℝ)/S)+(D:ℝ)/(3*S)=
    (((D:ℝ)+2*(a.radius:ℝ))/3)/S
  ring

#print axioms norm_coeffs
#print axioms coeffs_mulRaw
#print axioms norm_sub_round
#print axioms Ball.add_sound
#print axioms Ball.mul_sound
#print axioms Ball.scale_sound
#print axioms Ball.horner_sound
#print axioms Ball.divide_sound

end LanfordGrid
end FeigenbaumTangency
