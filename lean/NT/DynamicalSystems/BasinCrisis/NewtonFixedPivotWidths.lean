import NT.DynamicalSystems.BasinCrisis.NewtonActualFourRowSolve

namespace BasinCrisis
namespace CoupledNewtonData

/-- The fixed comparison widths sit below the active widths. The two
widths on which the fixed cohomology equations are solved are V and F;
J is used only for the fixed log mean. -/
structure NewtonFixedPivotWidths (s V F J : ℝ) : Prop where
  pos : 0 < J
  log : J < F
  tangent : F < V
  slow : V < s
  gap₁ : s-V ≤ 1
  gap₂ : V-F ≤ 1

namespace NewtonFixedPivotWidths

variable {s V F J : ℝ}

theorem direction_le (F₀ : NewtonFixedPivotWidths s V F J) : F ≤ s :=
  (F₀.tangent.trans F₀.slow).le

theorem log_le (F₀ : NewtonFixedPivotWidths s V F J) : J ≤ s :=
  F₀.log.le.trans F₀.direction_le

end NewtonFixedPivotWidths

end CoupledNewtonData
end BasinCrisis
