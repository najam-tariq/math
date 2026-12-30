import NT.DynamicalSystems.AutonomousAttractor.ClockMinimalParameters
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace AutonomousStrange

open Function Set
open scoped Topology
noncomputable section

namespace ClockMinimalSet

variable {X : Type*} [TopologicalSpace X]

def ForwardClosed (F : X→X) (K : Set X) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ MapsTo F K K

theorem closure_range_iterate (F : X→X) (hF : Continuous F) (x : X) :
    ForwardClosed F (closure (range (fun n : ℕ => F^[n] x))) := by
  refine ⟨⟨x,subset_closure ⟨0,rfl⟩⟩,isClosed_closure,?_⟩
  apply MapsTo.closure _ hF
  rintro _ ⟨n,rfl⟩
  exact ⟨n+1,iterate_succ_apply' F n x⟩

theorem exists_minimal_forwardClosed [CompactSpace X] (F : X→X) {K : Set X}
    (hK : ForwardClosed F K) :
    ∃ D ⊆ K, Minimal (ForwardClosed F) D := by
  let C := {D : Set X | D ⊆ K ∧ ForwardClosed F D}
  have hC : K ∈ C := ⟨Subset.rfl,hK⟩
  obtain ⟨D,hDK,hD⟩ := zorn_superset_nonempty C (fun c hc hchain hne => by
    letI : Nonempty c := hne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro V hV W hW
      by_cases h : V = W
      · subst W
        exact ⟨V,hV,Subset.rfl,Subset.rfl⟩
      · rcases hchain hV hW h with hvw | hwv
        · exact ⟨V,hV,Subset.rfl,hvw⟩
        · exact ⟨W,hW,hwv,Subset.rfl⟩
    have hin : (⋂₀ c).Nonempty := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      hdir (fun E hE => (hc hE).2.1)
      (fun E hE => (hc hE).2.2.1.isCompact) (fun E hE => (hc hE).2.2.1)
    obtain ⟨E,hE⟩ := hne
    refine ⟨⋂₀ c,⟨(sInter_subset_of_mem hE).trans (hc hE).1,hin,
      isClosed_sInter (fun V hV => (hc hV).2.2.1),?_⟩,fun _ hV => sInter_subset_of_mem hV⟩
    intro x hx
    apply mem_sInter.mpr
    intro V hV
    exact (hc hV).2.2.2 (mem_sInter.mp hx V hV)) K hC
  refine ⟨D,hDK,⟨hD.prop.2,?_⟩⟩
  intro E hE hED
  exact hD.le_of_le ⟨hED.trans hDK,hE⟩ hED

theorem eq_of_inter_nonempty {F : X→X} {D E : Set X}
    (hD : Minimal (ForwardClosed F) D) (hE : Minimal (ForwardClosed F) E)
    (h : (D ∩ E).Nonempty) : D = E := by
  have hI : ForwardClosed F (D ∩ E) :=
    ⟨h,hD.prop.2.1.inter hE.prop.2.1,fun _ hx => ⟨hD.prop.2.2 hx.1,hE.prop.2.2 hx.2⟩⟩
  exact (hD.eq_of_subset hI inter_subset_left).symm.trans
    (hE.eq_of_subset hI inter_subset_right)

section Circle

def turn (F : X→X) (β : UnitAddCircle) (z : X × UnitAddCircle) : X × UnitAddCircle :=
  (F z.1,z.2+β)

def shift (a : UnitAddCircle) (z : X × UnitAddCircle) : X × UnitAddCircle :=
  (z.1,z.2+a)

theorem continuous_turn {F : X→X} (hF : Continuous F) (β : UnitAddCircle) :
    Continuous (turn F β) :=
  (hF.comp continuous_fst).prodMk (continuous_snd.add continuous_const)

theorem continuous_shift (a : UnitAddCircle) : Continuous (shift (X := X) a) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

omit [TopologicalSpace X] in
theorem shift_shift (a b : UnitAddCircle) (z : X×UnitAddCircle) :
    shift b (shift a z) = shift (a+b) z := by simp [shift,add_assoc]

omit [TopologicalSpace X] in
@[simp] theorem shift_zero (z : X×UnitAddCircle) : shift 0 z = z := by
  cases z
  simp [shift]

theorem preimage_shift_neg (a : UnitAddCircle) (D : Set (X×UnitAddCircle)) :
    (shift (-a)) ⁻¹' ((shift a) ⁻¹' D) = D := by
  ext z
  simp only [mem_preimage,shift_shift,neg_add_cancel,shift_zero]

omit [TopologicalSpace X] in
theorem shift_turn (F : X→X) (β a : UnitAddCircle) (z : X×UnitAddCircle) :
    shift a (turn F β z)=turn F β (shift a z) := by
  simp [shift,turn,add_right_comm]

theorem forwardClosed_preimage_shift {F : X→X} {β : UnitAddCircle} {D : Set (X×UnitAddCircle)}
    (hD : ForwardClosed (turn F β) D) (a : UnitAddCircle) :
    ForwardClosed (turn F β) (shift a ⁻¹' D) := by
  obtain ⟨z,hz⟩ := hD.1
  refine ⟨⟨shift (-a) z,?_⟩,hD.2.1.preimage (continuous_shift a),?_⟩
  · simpa only [mem_preimage,shift_shift,neg_add_cancel,shift_zero] using hz
  · intro y hy
    change shift a (turn F β y)∈D
    rw [shift_turn]
    exact hD.2.2 hy

theorem minimal_preimage_shift {F : X→X} {β : UnitAddCircle} {D : Set (X×UnitAddCircle)}
    (hD : Minimal (ForwardClosed (turn F β)) D) (a : UnitAddCircle) :
    Minimal (ForwardClosed (turn F β)) (shift a ⁻¹' D) := by
  refine ⟨forwardClosed_preimage_shift hD.prop a,?_⟩
  intro E hE hED
  have h := hD.le_of_le (forwardClosed_preimage_shift hE (-a))
    (show shift (-a) ⁻¹' E ⊆ D by
      rw [← preimage_shift_neg a D]
      exact preimage_mono hED)
  intro z hz
  have hz' : shift (-a) (shift a z)∈E := h hz
  simpa only [shift_shift,add_neg_cancel,shift_zero] using hz'

/-- Circle translations preserving the full closed set. -/
def stabilizer (D : Set (X×UnitAddCircle)) : AddSubgroup UnitAddCircle where
  carrier := {a | shift a ⁻¹' D = D}
  zero_mem' := by
    change shift 0 ⁻¹' D = D
    ext z
    simp only [mem_preimage,shift_zero]
  add_mem' := by
    intro a b ha hb
    change shift a ⁻¹' D = D at ha
    change shift b ⁻¹' D = D at hb
    change shift (a+b) ⁻¹' D = D
    have he : shift (a+b) ⁻¹' D = shift a ⁻¹' (shift b ⁻¹' D) := by
      ext z
      simp only [mem_preimage,shift_shift]
    rw [he,hb,ha]
  neg_mem' := by
    intro a ha
    change shift a ⁻¹' D = D at ha
    change shift (-a) ⁻¹' D = D
    nth_rw 1 [← ha]
    exact preimage_shift_neg a D

theorem stabilizer_mem_iff_mapsTo {F : X→X} {β : UnitAddCircle} {D : Set (X×UnitAddCircle)}
    (hD : Minimal (ForwardClosed (turn F β)) D) {a : UnitAddCircle} :
    a ∈ stabilizer D ↔ MapsTo (shift a) D D := by
  change shift a ⁻¹' D = D ↔ D ⊆ shift a ⁻¹' D
  constructor
  · intro h
    rw [h]
  · intro h
    exact ((minimal_preimage_shift hD a).eq_of_subset hD.prop h).symm

theorem stabilizer_closed {F : X→X} {β : UnitAddCircle} {D : Set (X×UnitAddCircle)}
    (hD : Minimal (ForwardClosed (turn F β)) D) :
    IsClosed (stabilizer D : Set UnitAddCircle) := by
  have hEq : (stabilizer D : Set UnitAddCircle) = ⋂ z : D, (fun a => shift a z.1) ⁻¹' D := by
    ext a
    change a ∈ stabilizer D ↔ _
    simp only [mem_iInter,mem_preimage,stabilizer_mem_iff_mapsTo hD,MapsTo,Subtype.forall]
  rw [hEq]
  refine isClosed_iInter fun z => hD.prop.2.1.preimage ?_
  exact continuous_const.prodMk (continuous_const.add continuous_id)

theorem same_fiber_sub_mem_stabilizer {F : X→X} {β : UnitAddCircle} {D : Set (X×UnitAddCircle)}
    (hD : Minimal (ForwardClosed (turn F β)) D) {x : X} {a b : UnitAddCircle}
    (ha : (x,a)∈D) (hb : (x,b)∈D) :
    b-a ∈ stabilizer D := by
  change shift (b-a) ⁻¹' D = D
  refine eq_of_inter_nonempty (minimal_preimage_shift hD _) hD ⟨(x,a),?_,ha⟩
  simpa [shift,add_sub_cancel_left] using hb

theorem fiber_nonempty {F : X→X} (hFmin : ∀ x, DenseRange (fun n : ℕ => F^[n] x))
    {β : UnitAddCircle} {D : Set (X×UnitAddCircle)} (hD : ForwardClosed (turn F β) D)
    (x : X) : ∃ a, (x,a)∈D := by
  let B := Prod.fst '' D
  have hC : IsClosed B := isClosedMap_fst_of_compactSpace D hD.2.1
  obtain ⟨z,hz⟩ := hD.1
  have hM : MapsTo F B B := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨turn F β y,hD.2.2 hy,rfl⟩
  have hR : range (fun n : ℕ => F^[n] z.1) ⊆ B := by
    rintro _ ⟨n,rfl⟩
    exact hM.iterate n ⟨z,hz,rfl⟩
  have hx : x∈B := closure_minimal hR hC (hFmin z.1 x)
  rcases hx with ⟨⟨x',a⟩,ha,rfl⟩
  exact ⟨a,ha⟩

/-- A proper minimal subset with full base projection has a proper circle stabilizer. -/
theorem stabilizer_nondense {F : X→X} (hFmin : ∀ x, DenseRange (fun n : ℕ => F^[n] x))
    {β : UnitAddCircle} {D : Set (X×UnitAddCircle)} (hD : Minimal (ForwardClosed (turn F β)) D)
    (hDne : D≠univ) : ¬ Dense (stabilizer D : Set UnitAddCircle) := by
  intro h
  have htop : (stabilizer D : Set UnitAddCircle)=univ := (stabilizer_closed hD).closure_eq.symm.trans h.closure_eq
  apply hDne
  apply eq_univ_of_forall
  rintro ⟨x,a⟩
  obtain ⟨b,hb⟩ := fiber_nonempty hFmin hD.prop x
  have he : a-b∈stabilizer D := by change a-b∈(stabilizer D : Set UnitAddCircle); simp [htop]
  have hM := (stabilizer_mem_iff_mapsTo hD).mp he hb
  simpa [shift,add_sub_cancel_left] using hM

theorem exists_annihilator (H : AddSubgroup UnitAddCircle) (hH : ¬ Dense (H : Set UnitAddCircle)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a ∈ H, m • a = 0 := by
  have h := mt AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr hH
  push Not at h
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨addOrderOf a,Nat.pos_of_ne_zero ha,?_⟩
  intro x hx
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [smul_comm,addOrderOf_nsmul_eq_zero,zsmul_zero]

/-- The multiple of the phase determined by a minimal fiber is independent of
the point in that fiber and is a continuous eigenfunction of the base. -/
theorem eigen_from_proper_minimal_set (F : X → X)
    (hFmin : ∀ x, DenseRange (fun n : ℕ => F^[n] x))
    (β : UnitAddCircle) {D : Set (X×UnitAddCircle)}
    (hD : Minimal (ForwardClosed (turn F β)) D) (hDne : D ≠ univ) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : C(X, UnitAddCircle), ∀ x, g (F x) = g x + m • β := by
  obtain ⟨m,hm,hM⟩ := exists_annihilator (stabilizer D) (stabilizer_nondense hFmin hD hDne)
  let f (x : X) := (fiber_nonempty hFmin hD.prop x).choose
  have hf (x : X) : (x,f x)∈D := (fiber_nonempty hFmin hD.prop x).choose_spec
  let g (x : X) := m • f x
  have hg {x : X} {a : UnitAddCircle} (ha : (x,a)∈D) : m • a = g x := by
    have h := hM (a-f x) (same_fiber_sub_mem_stabilizer hD (hf x) ha)
    rw [nsmul_sub,sub_eq_zero] at h
    exact h
  have hgc : Continuous g := by
    apply continuous_iff_isClosed.mpr
    intro K hK
    have hmap : Continuous (fun z : X×UnitAddCircle => m • z.2) :=
      (continuous_const_smul m).comp continuous_snd
    have he : g ⁻¹' K = Prod.fst '' (D ∩ (fun z : X×UnitAddCircle => m • z.2) ⁻¹' K) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x,f x),⟨hf x,hx⟩,rfl⟩
      · rintro ⟨⟨x',a⟩,⟨ha,hK'⟩,rfl⟩
        change g x' ∈ K
        exact hg ha ▸ hK'
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hD.prop.2.1.inter (hK.preimage hmap))
  refine ⟨m,hm,⟨g,hgc⟩,?_⟩
  intro x
  have h := hg (hD.prop.2.2 (hf x))
  change m • (f x+β) = g (F x) at h
  change g (F x)=g x+m • β
  rw [← h,nsmul_add]

variable [CompactSpace X]

/-- Any actual failure of forward minimality in the product produces a
nonzero degree circle eigenvalue of the base. -/
theorem eigen_from_bad_rotation (F : X→X) (hF : Continuous F)
    (hFmin : ∀ x, DenseRange (fun n : ℕ => F^[n] x)) (β : UnitAddCircle)
    (hbad : ¬ ∀ z, DenseRange (fun n : ℕ => (turn F β)^[n] z)) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : C(X, UnitAddCircle), ∀ x, g (F x) = g x + m • β := by
  push Not at hbad
  obtain ⟨z,hz⟩ := hbad
  obtain ⟨D,hD,hmin⟩ := exists_minimal_forwardClosed (turn F β)
    (closure_range_iterate (turn F β) (continuous_turn hF β) z)
  refine eigen_from_proper_minimal_set F hFmin β hmin ?_
  intro he
  apply hz
  rw [DenseRange,Dense,← eq_univ_iff_forall]
  exact univ_subset_iff.mp (he ▸ hD)

#print axioms exists_minimal_forwardClosed
#print axioms same_fiber_sub_mem_stabilizer
#print axioms eigen_from_bad_rotation

end Circle
end ClockMinimalSet
end
end AutonomousStrange
