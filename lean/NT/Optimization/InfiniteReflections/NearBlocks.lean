import NT.Optimization.InfiniteReflections.CircleCuts

namespace GaoHan

open Set Filter
open scoped Topology RealInnerProductSpace Pointwise

noncomputable section

section Group

variable {G : Type*} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]

/-- Arbitrarily late positive powers return near identity. The proof
takes two points of a convergent subsequence with a prescribed index gap. -/
theorem late_pow_near_one (g : G) (N : ℕ) {U : Set G} (hU : U∈𝓝 (1:G)) :
    ∃ n≥N, g^n∈U := by
  obtain ⟨x,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n : ℕ=>g^n)
  have hN : Tendsto (fun n : ℕ=>g^φ (N+n)) atTop (𝓝 x) := by
    apply h.comp
    exact tendsto_atTop.2 (fun b=>eventually_atTop.2 ⟨b,fun a ha=>by omega⟩)
  have hlim : Tendsto (fun n : ℕ => g^φ (N+n) * (g^φ n)⁻¹) atTop (𝓝 (1:G)) := by
    simpa only [mul_inv_cancel] using hN.mul h.inv
  have hh := hlim.eventually_mem hU
  obtain ⟨k,hk⟩ := hh.exists
  have hle : N+φ k ≤ φ (N+k) := hφ.add_le_nat N k
  let n := φ (N+k)-φ k
  refine ⟨n,by dsimp [n]; omega,?_⟩
  have he : φ (N+k)=n+φ k := by dsimp [n]; omega
  rw [he,pow_add,mul_assoc,mul_inv_cancel,mul_one] at hk
  exact hk

theorem late_pow_avoiding_finite (g : G) {V : Type*} {q : ℕ→V}
    (hq : Function.Injective q) {s : Set V} (hs : s.Finite) (N : ℕ)
    {U : Set G} (hU : U∈𝓝 (1:G)) :
    ∃ n≥N, g^n∈U ∧ q n∉s := by
  have hbad : (q ⁻¹' s).Finite := hs.preimage hq.injOn
  obtain ⟨C,hC⟩ := hbad.bddAbove
  obtain ⟨n,hn,hnU⟩ := late_pow_near_one g (max N (C+1)) hU
  refine ⟨n,(le_max_left _ _).trans hn,hnU,?_⟩
  intro h
  have hle : n≤C := hC h
  have hlt : C+1≤n := (le_max_right _ _).trans hn
  omega

end Group

section Action

variable {G V : Type*} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MulAction G V]

variable (hinner : ∀ (g : G) (x y : V), inner ℝ (g • x) (g • y)=inner ℝ x y)

include hinner

private theorem point_act_unit {x : V} (hx : ‖x‖=1) (g : G) : ‖g • x‖=1 := by
  have hh := hinner g x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx] at hh
  nlinarith [norm_nonneg (g • x)]

private theorem circle_of_pow (A : G) {a b : V} (ha : A • a=a)
    (hb : ‖b‖=1) (hab : inner ℝ a b=1/2) (n : ℕ) :
    (A^n) • b∈axisCircle a := by
  have he : (A^n) • a=a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,ha,ih]
  refine ⟨point_act_unit hinner hb _,?_⟩
  have hh := hinner (A^n) a b
  rw [he,hab] at hh
  exact hh

private theorem inner_moved_inverse (g : G) (x z : V) :
    inner ℝ (g • x) z=inner ℝ x (g⁻¹ • z) := by
  have hh := hinner g x (g⁻¹ • z)
  rwa [smul_inv_smul] at hh

/-- One order of the two blocks suffices unless the forbidden point is
exactly the first axis. Each chosen power avoids finitely many orbit
positions while returning to an arbitrarily small identity neighborhood. -/
theorem near_ordered_blocks_omit (hdim : Module.finrank ℝ V=3) (A B : G)
    {a b z : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hz : ‖z‖=1)
    (hab : inner ℝ a b=1/2) (hna : z≠a)
    (hA : A • a=a) (hB : B • b=b)
    (hAo : Function.Injective (fun k : ℕ=>(A^k) • b))
    (hBo : Function.Injective (fun k : ℕ=>(B^k) • a))
    (N : ℕ) {U : Set G} (hU : U∈𝓝 (1:G)) :
    ∃ k≥N, ∃ l≥N, A^k∈U ∧ B^l∈U ∧
      z∉ (fun x : V => (A^k*B^l) • x) '' (axisCircle a ∪ axisCircle b) := by
  let F := (axisCircle a∩axisCircle z) ∪ ({z} : Set V)
  have hF : F.Finite :=
    (different_axis_cut_finite hdim ha hz hna).union (Set.finite_singleton _)
  obtain ⟨k,hk,hkU,hkF⟩ := late_pow_avoiding_finite A hAo hF N hU
  have hka := circle_of_pow hinner A hA hb hab k
  have hkb : inner ℝ z ((A^k) • b) ≠ 1/2 := by
    intro hm
    exact hkF (Or.inl ⟨hka,⟨hka.1,hm⟩⟩)
  let y := (A^k)⁻¹ • z
  have hy : ‖y‖=1 := point_act_unit hinner hz _
  have hyb : y≠b := by
    intro he
    have hh := congrArg (fun x : V => (A^k) • x) he
    change (A^k) • ((A^k)⁻¹ • z)=(A^k) • b at hh
    rw [smul_inv_smul] at hh
    exact hkF (Or.inr (Set.mem_singleton_iff.mpr hh.symm))
  let H := axisCircle b∩axisCircle y
  have hH := different_axis_cut_finite hdim hb hy hyb
  obtain ⟨l,hl,hlU,hlH⟩ := late_pow_avoiding_finite B hBo hH N hU
  have hba : inner ℝ b a=1/2 := (real_inner_comm a b).trans hab
  have hla := circle_of_pow hinner B hB ha hba l
  have hlb : inner ℝ y ((B^l) • a) ≠ 1/2 := by
    intro hm
    exact hlH ⟨hla,⟨hla.1,hm⟩⟩
  refine ⟨k,hk,l,hl,hkU,hlU,?_⟩
  rintro ⟨u,hu,he⟩
  change (A^k*B^l) • u=z at he
  rcases hu with hu|hu
  · apply hlb
    rw [real_inner_comm ((B^l) • a) y]
    change inner ℝ ((B^l) • a) ((A^k)⁻¹ • z)=1/2
    rw [←inner_moved_inverse hinner, ←mul_smul,←he,hinner]
    exact hu.2
  · apply hkb
    have hFix : ∀ t : ℕ, (B^t) • b=b := by
      intro t
      induction t with
      | zero => simp
      | succ i ih => rw [pow_succ,mul_smul,hB,ih]
    have hh : (A^k*B^l) • b=(A^k) • b := by rw [mul_smul,hFix]
    rw [←hh,←he,hinner]
    exact (real_inner_comm b u).trans hu.2

/-- Choose either block order so that the shifted limiting circles omit
the prescribed sphere point. No inverse-function chart is needed. -/
theorem near_blocks_omit (hdim : Module.finrank ℝ V=3) (A B : G)
    {a b z : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hz : ‖z‖=1)
    (hab : inner ℝ a b=1/2) (hA : A • a=a) (hB : B • b=b)
    (hAo : Function.Injective (fun k : ℕ=>(A^k) • b))
    (hBo : Function.Injective (fun k : ℕ=>(B^k) • a))
    (N : ℕ) {U : Set G} (hU : U∈𝓝 (1:G)) :
    ∃ k≥N, ∃ l≥N, A^k∈U ∧ B^l∈U ∧
      (z∉ (fun x : V => (A^k*B^l) • x) '' (axisCircle a∪axisCircle b) ∨
       z∉ (fun x : V => (B^l*A^k) • x) '' (axisCircle a∪axisCircle b)) := by
  by_cases hza : z=a
  · have hzb : z≠b := by
      intro he
      rw [←he,hza,real_inner_self_eq_norm_sq,ha] at hab
      norm_num at hab
    have hba : inner ℝ b a=1/2 := (real_inner_comm a b).trans hab
    obtain ⟨l,hl,k,hk,hlU,hkU,h⟩ :=
      near_ordered_blocks_omit hinner hdim B A hb ha hz hba hzb hB hA hBo hAo N hU
    rw [Set.union_comm] at h
    exact ⟨k,hk,l,hl,hkU,hlU,Or.inr h⟩
  · obtain ⟨k,hk,l,hl,hkU,hlU,h⟩ :=
      near_ordered_blocks_omit hinner hdim A B ha hb hz hab hza hA hB hAo hBo N hU
    exact ⟨k,hk,l,hl,hkU,hlU,Or.inl h⟩

end Action

#print axioms late_pow_near_one
#print axioms near_blocks_omit

end
end GaoHan
