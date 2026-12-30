import NT.DynamicalSystems.SpatialUniversality.Stationarity

namespace FeigenbaumSpatial

open Set Filter Function
open scoped Topology

def dilation (u σ y : ℝ) : ℝ := u+σ*(y-u)

@[simp] theorem dilation_one (u y : ℝ) : dilation u 1 y=y := by
  unfold dilation
  ring

theorem dilation_hasDerivAt (u y σ : ℝ) :
    HasDerivAt (fun z => dilation u z y) (y-u) σ := by
  simpa [dilation] using (((hasDerivAt_id σ).mul_const (y-u)).const_add u)

/-- The two normalized families are intertwined at the accumulation
parameter and for a left neighborhood of it. No differentiability of
the reparametrization or of the coordinate near the preimage is assumed. -/
def FamilyIntertwines (I : Set ℝ) (u : ℝ) (F G H τ : ℝ → ℝ) : Prop :=
  τ 1=1 ∧ ∀ x∈I, H (F x)=G (H x) ∧
    ∀ᶠ σ in 𝓝[<] (1:ℝ), H (dilation u σ (F x))=dilation (H u) (τ σ) (G (H x))

theorem FamilyIntertwines.range_identity {I : Set ℝ} {u : ℝ} {F G H τ : ℝ → ℝ}
    (h : FamilyIntertwines I u F G H τ) {y : ℝ} (hy : y∈F '' I) :
    (fun σ => H (dilation u σ y)-H u) =ᶠ[𝓝[<] (1:ℝ)] fun σ => τ σ*(H y-H u) := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨hbase,hfamily⟩ := h.2 x hx
  filter_upwards [hfamily] with σ hσ
  rw [hσ,← hbase,dilation]
  ring

theorem forced_left_reparam_derivative {u D : ℝ} {H τ : ℝ → ℝ}
    (hu : u<0) (hH : StrictMono H) (hd : HasDerivAt H D 0) (hτ : τ 1=1)
    (he : (fun σ => H (dilation u σ 0)-H u) =ᶠ[𝓝[<] (1:ℝ)]
      fun σ => τ σ*(H 0-H u)) :
    HasDerivWithinAt τ (D*(0-u)/(H 0-H u)) (Iio 1) 1 := by
  have hp : 0<H 0-H u := sub_pos.mpr (hH hu)
  have hD := ((hd.comp_of_eq (1:ℝ) (dilation_hasDerivAt u 0 1)
    (dilation_one u 0).symm).sub_const (H u)).div_const (H 0-H u)
  apply hD.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [he] with σ hσ
    change τ σ=(H (dilation u σ 0)-H u)/(H 0-H u)
    rw [hσ,mul_div_cancel_right₀ _ hp.ne']
  · change τ 1=(H (dilation u 1 0)-H u)/(H 0-H u)
    rw [hτ,dilation_one,div_self hp.ne']

theorem forced_left_coordinate_derivative {u y d : ℝ} {H τ : ℝ → ℝ}
    (hy : u<y) (hτ₁ : τ 1=1) (hτ : HasDerivWithinAt τ d (Iio 1) 1)
    (he : (fun σ => H (dilation u σ y)-H u) =ᶠ[𝓝[<] (1:ℝ)]
      fun σ => τ σ*(H y-H u)) :
    HasDerivWithinAt H (d*(H y-H u)/(y-u)) (Iio y) y := by
  have hR := (hτ.mul_const (H y-H u)).add_const (H u)
  have hL : HasDerivWithinAt (fun σ => H (dilation u σ y)) (d*(H y-H u)) (Iio 1) 1 := by
    apply hR.congr_of_eventuallyEq
    · filter_upwards [he] with σ hσ
      linarith only [hσ]
    · simp [hτ₁,dilation_one]
  let A : ℝ → ℝ := fun x => (x-u)/(y-u)
  have hA : HasDerivAt A (1/(y-u)) y :=
    ((hasDerivAt_id y).sub_const u).div_const (y-u)
  have hn : 0<y-u := sub_pos.mpr hy
  have hA₁ : A y=1 := div_self hn.ne'
  have hmap : MapsTo A (Iio y) (Iio 1) := by
    intro x hx
    change (x-u)/(y-u)<1
    exact (div_lt_one hn).2 (sub_lt_sub_right hx u)
  have hc := hL.comp_of_eq y hA.hasDerivWithinAt hmap hA₁.symm
  rw [mul_one_div] at hc
  have hh : (fun σ => H (dilation u σ y)) ∘ A=H := by
    ext x
    change H (u+(x-u)/(y-u)*(y-u))=H x
    rw [div_mul_cancel₀ _ hn.ne']
    congr 1
    ring
  rwa [hh] at hc

/-- A one-sided reparametrization already forces a positive left
derivative of the coordinate at the stationary preimage. Hence the new
map cannot have a nonzero derivative there. -/
theorem no_stationary_repair_in_family
    {I : Set ℝ} {u q D g : ℝ} {F G H τ : ℝ → ℝ}
    (hu : u<0) (huq : u<q) (hD : 0<D) (hH : StrictMono H)
    (hH₀ : HasDerivAt H D 0) (hI : I∈𝓝 q) (hqI : q∈I)
    (hzero : 0∈F '' I) (hpre : q∈F '' I)
    (hFq : F q=0) (hFlat : HasDerivAt F 0 q)
    (hFamily : FamilyIntertwines I u F G H τ)
    (hG : HasDerivAt G g (H q)) :
    g=0 := by
  let d := D*(0-u)/(H 0-H u)
  let L := d*(H q-H u)/(q-u)
  have hd : 0<d :=
    div_pos (mul_pos hD (sub_pos.mpr hu)) (sub_pos.mpr (hH hu))
  have hL : 0<L :=
    div_pos (mul_pos hd (sub_pos.mpr (hH huq))) (sub_pos.mpr huq)
  have hτ := forced_left_reparam_derivative hu hH hH₀ hFamily.1
    (hFamily.range_identity hzero)
  have hLeft : HasDerivWithinAt H L (Iio q) q :=
    forced_left_coordinate_derivative huq hFamily.1 hτ (hFamily.range_identity hpre)
  have hGF := hG.comp_hasDerivWithinAt q hLeft
  have hHF : HasDerivAt (H ∘ F) 0 q := by
    simpa using hH₀.comp_of_eq q hFlat hFq.symm
  have he : G ∘ H =ᶠ[𝓝[Iio q] q] H ∘ F := by
    filter_upwards [(show ∀ᶠ y in 𝓝 q, y∈I from hI).filter_mono nhdsWithin_le_nhds] with x hx
    exact (hFamily.2 x hx).1.symm
  have hz := hHF.hasDerivWithinAt.congr_of_eventuallyEq he (hFamily.2 q hqI).1.symm
  have hp : g*L=0 := (hGF.derivWithin (uniqueDiffWithinAt_Iio q)).symm.trans
    (hz.derivWithin (uniqueDiffWithinAt_Iio q))
  exact (mul_eq_zero.mp hp).resolve_right hL.ne'

/-- In the archived core, the point q really is in the range: the
quadratic tip takes value 1 at zero, and the stationary inverse takes
value 0 at q. -/
theorem quadratic_core_no_multiplicative_repair
    {a q u D g : ℝ} {F G H τ : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hu : u<0) (hD : 0<D)
    (hq : q∈Icc (0:ℝ) 1) (hfix : transition a q=q)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a)
    (hFC : ContinuousOn F (Icc 0 q)) (hFd : DifferentiableAt ℝ F q)
    (hH : StrictMono H) (hH₀ : HasDerivAt H D 0)
    (hFamily : FamilyIntertwines (core a) u F G H τ)
    (hG : HasDerivAt G g (H q)) :
    g=0 := by
  obtain ⟨hl,hr⟩ := fixed_mem ha ha' hq hfix
  have hq₀ : 0<q := by linarith
  have hm : q∈Ioo (-a) 1 := ⟨by linarith,hr⟩
  obtain ⟨hzero,hflat⟩ := fixed_inverse_stationary ha ha' hq hfix hscale hFd
  have hqI : q∈core a := Ioo_subset_Icc_self hm
  have h₀ : F 0=1 := by rw [htip 0 ⟨by linarith,ha.le⟩]; simp
  have hpre : q∈F '' Icc (0:ℝ) q := by
    apply intermediate_value_Icc' hq₀.le hFC
    rw [hzero,h₀]
    exact hq
  have hsub : Icc (0:ℝ) q ⊆ core a := fun _ hx =>
    ⟨(neg_nonpos.mpr ha.le).trans hx.1,hx.2.trans hq.2⟩
  exact no_stationary_repair_in_family hu (hu.trans hq₀) hD hH hH₀
    (Icc_mem_nhds hm.1 hm.2) hqI ⟨q,hqI,hzero⟩ (image_mono hsub hpre)
    hzero hflat hFamily hG

#print axioms quadratic_core_no_multiplicative_repair

end FeigenbaumSpatial
