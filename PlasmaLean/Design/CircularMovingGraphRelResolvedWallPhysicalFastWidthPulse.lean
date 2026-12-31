/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthEndpoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaws

/-! # Pulses and the four thermal path laws at the least admissible width -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open Mild.Pulse.Spatial Cuts Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Orbit

variable {ε δ : ℝ} {b : Family J x (Spatial.chargeUnit ε) M 10}

/-- At every admissible reference radius the endpoint is an actual matched
preparation supporting the ten-second physical evolution. The required
strengths and the field cap need only be uniform *after* fixing the width. -/
theorem Fixed.pulse (g : Fixed b W D δ) (hr : r ∈ Ioc (0:ℝ) δ)
    (pw : 0 < w) :
    threshold J x (Spatial.chargeUnit ε) r (D r) ≤ w ↔
    ∃ d : Loaded b W D w (w/r),
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, charges (Spatial.chargeUnit ε) i ≠ 0 → H ≤ α i) →
      ∃ z : Physical d L hi α K, ∃ Q : Fin 4 → Measure Book,
        ∀ i, ∃ B, WeakSDE (domain b.R (w/r)) z.system i (Q i) B := by
  constructor
  · intro h
    obtain ⟨d⟩ := (g.iff hr pw).mpr h
    obtain ⟨L₀,e,k⟩ := fixed_laws b pw
    exact ⟨d,L₀,e,fun L hl F hf hi => k L hl F hf hi d⟩
  rintro ⟨d,_⟩
  exact (g.iff hr pw).mp ⟨d⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
