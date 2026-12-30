import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFreeInterior

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def newtonDirectionRestrict {R s : ℝ} (h : s ≤ R) (p : NewtonDirections (NewtonAnalytic R)) :
    NewtonDirections (NewtonAnalytic s) :=
  (newtonRestrict h p.1,newtonRestrict h p.2.1,newtonRestrict h p.2.2.1,p.2.2.2.1,p.2.2.2.2)

theorem newtonDirectionRestrict_size {R s : ℝ} (h : s ≤ R) (p : NewtonDirections (NewtonAnalytic R)) :
    newtonDirectionSize (newtonDirectionRestrict h p) ≤ newtonDirectionSize p := by
  have hp := (newtonDirectionSize_le p _).1 le_rfl
  exact (newtonDirectionSize_le _ _).2
    ⟨(newtonRestrict_val_norm_le _ _).trans hp.1, (newtonRestrict_val_norm_le _ _).trans hp.2.1,
      (newtonRestrict_val_norm_le _ _).trans hp.2.2.1, hp.2.2.2.1,hp.2.2.2.2⟩

theorem newtonDirectionRestrict_difference {R s : ℝ} (h : s ≤ R) (p q : NewtonDirections (NewtonAnalytic R)) :
    newtonDirectionRestrict h (p-q) = newtonDirectionRestrict h p-newtonDirectionRestrict h q := by
  simp [newtonDirectionRestrict,Prod.mk_sub_mk, map_sub]
  rfl

theorem newtonDirectionRestrict_pure {R s : ℝ} (h : s ≤ R) :
    newtonDirectionRestrict h (newtonPureSlow R) = newtonPureSlow s := by
  simp [newtonDirectionRestrict,newtonPureSlow]

theorem directionq_restrict {R s : ℝ} (h : s ≤ R)
    (S : NewtonSlowReduction (NewtonAnalytic R)) (W : NewtonTangentReduction (NewtonAnalytic R))
    (y q : NewtonAnalytic R) :
    newtonDirectionRestrict h (directionq S W y q) =
      directionq (mapSlow (newtonRestrict h) S) (mapTangent (newtonRestrict h) W)
        (newtonRestrict h y) (newtonRestrict h q) := by
  simp [newtonDirectionRestrict,directionq,mapSlow,mapTangent]

/-- The active free vector is exactly the restriction of the vector
assembled on the two fixed strips. Both mean-zero cohomology solves
are used: the angular slow one and the free tangent one. -/
theorem fixed_free_direction_restrict {W V S T α γ τ : ℝ}
    (hT : 0 < T) (hTS : T ≤ S) (hSW : S ≤ W) (hVW : V ≤ W) (hTV : T ≤ V)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ)
    (BW : CoupledNewtonData (NewtonAnalytic W)) (SW : NewtonSlowReduction (NewtonAnalytic W))
    (Y : NewtonAnalytic W) (Z : NewtonAnalytic V) (y0 yv : NewtonAnalytic S) (tq : NewtonAnalytic T)
    (hYMean : newtonMean (hT.trans_le (hTS.trans hSW)) Y = 0)
    (hZMean : newtonMean (hT.trans_le hTV) Z = 0)
    (hYvMean : newtonMean (hT.trans_le hTS) yv = 0)
    (hTqMean : newtonMean hT tq = 0)
    (hyv : newtonCohomology S α yv = newtonRestrict hSW (newtonCohomology W α Y)) :
    let ψ := newtonRestrict hSW
    let φ := newtonRestrict hVW
    let χ := newtonRestrict hTS
    let hW := hT.trans_le (hTS.trans hSW)
    let hS := hT.trans_le hTS
    let TW := BW.reduceTangent (newtonMean hW) SW 0 Y
    let TS := (BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) y0 yv
    newtonCohomology V α Z = φ TW.tangentq →
    newtonCohomology T α tq = χ TS.tangentq →
    directionq (mapSlow χ (mapSlow ψ SW)) (mapTangent χ TS) (χ yv) tq =
      newtonDirectionRestrict hTV (directionq (mapSlow φ SW) (mapTangent φ TW) (φ Y) Z) := by
  let ψ := newtonRestrict hSW
  let φ := newtonRestrict hVW
  let χ := newtonRestrict hTS
  let ρ := newtonRestrict hTV
  let hW := hT.trans_le (hTS.trans hSW)
  let hS := hT.trans_le hTS
  let TW := BW.reduceTangent (newtonMean hW) SW 0 Y
  let TS := (BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) y0 yv
  dsimp only
  intro hZ htq
  have hy : yv = ψ Y :=
    newton_normalized_response_restrict hS hSW hγ hα hyv (hYvMean.trans hYMean.symm)
  have hswap :
      (BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) (ψ 0) (ψ Y) = mapTangent ψ TW :=
    map_tangent_reduction ψ BW _ _ (fun a => newtonRestrict_mean hSW hS hW a) SW 0 Y
  have hqeq : TS.tangentq = ψ TW.tangentq := by
    change ((BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) y0 yv).tangentq = _
    rw [hy]
    change ((BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) (ψ 0) (ψ Y)).tangentq = _
    rw [hswap]
    rfl
  have hveq : TS.vq = TW.vq := by
    change ((BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) y0 yv).vq = _
    rw [hy]
    change ((BW.map ψ).reduceTangent (newtonMean hS) (mapSlow ψ SW) (ψ 0) (ψ Y)).vq = _
    rw [hswap]
    rfl
  have htq' : tq = ρ Z := by
    apply newton_normalized_response_restrict hT hTV hγ hα
    · rw [hZ]
      change newtonCohomology T α tq = ρ (φ TW.tangentq)
      change newtonCohomology T α tq = χ TS.tangentq at htq
      rw [htq,hqeq]
      rfl
    · exact hTqMean.trans hZMean.symm
  rw [directionq_restrict hTV]
  change directionq (mapSlow χ (mapSlow ψ SW)) (mapTangent χ TS) (χ yv) tq =
    directionq (mapSlow ρ (mapSlow φ SW)) (mapTangent ρ (mapTangent φ TW)) (ρ (φ Y)) (ρ Z)
  rw [htq',hy]
  have hqV : χ (ψ Y) = ρ (φ Y) := rfl
  rw [hqV]
  unfold directionq
  change (_ • _,_ • _+1,_,_ * _,_) = (_ • _,_ • _+1,_,_ * _,_)
  simp only [mapTangent,mapSlow,hveq]
  rfl

#print axioms newtonDirectionRestrict_size
#print axioms directionq_restrict
#print axioms fixed_free_direction_restrict

end
end CoupledNewtonData
end BasinCrisis
