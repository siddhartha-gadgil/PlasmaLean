/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedStrong
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUncut

/-! # Fast thermal relaxation in the presence of freely streaming neutrons -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

/-- The threshold is independent of the neutron strength, which can in
particular vanish. All records with these same launch and aperture data
obey the bound. The neutron **density** is not asserted to converge here. -/
theorem fixed_charged (b : Family J x (Spatial.chargeUnit ε) M 10) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
      Chamber d L hi ∧ Charged.Controlled d L hi ∧
      ∃ Y, Isotropic d L hi Y ∧
        ∀ s ∈ Ioo (0:ℝ) 10, ∀ η > (0:ℝ),
        ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
        ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc s (10:ℝ), ∃ F : Species.Phase → ℝ,
          Bound ((Mild.marked Charged.slots).indicator (F - ⇑(Y t))) η ∧
          ∀ᵐ x, ∀ᵐ p ∂Species.μ, F (x,p) = r.cells t x p := by
  obtain ⟨L₀,l,g⟩ := fixed_chamber b pw
  obtain ⟨L₁,_,o⟩ := charged_controlled b pw
  refine ⟨max L₀ L₁,l.trans_le (le_max_left ..),?_⟩
  intro L q F f hi Λ W S d
  have h := g L (max_le_iff.mp q).1 F f hi d
  have e := o L (max_le_iff.mp q).2 F f hi d
  obtain ⟨Y,y⟩ := h.limit
  exact ⟨h,e,Y,y,fun _ p _ a => e.strong y p a⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
