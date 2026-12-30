/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableStrip

/-! # Contact under time-varying electromagnetic perturbations on a compact strip -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

/-- A bound on the mass of entire histories contacting a moving-field
barrier. No homogeneous profile is assumed. The area of integration is
the physical strip intersected with the observation domain over the
whole pulse, with the actual number density and fields. -/
theorem localized_l2 (reg : Cuts.Regular D) (m : IsCompact A) (i : Fin 4)
    (p : Gross.Tree.Kinetic.Process D y i P) (l : u ∈ tests y i)
    (pa : 0 < a)
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a)
    (b : ∀ᵐ s ∂occupied D y i 0 10,
      Maximal.collarCost y i u a s ≤ charge B ℓ y A i b₀ b₁ b₂ b₃ s)
    (q : 0 ≤ b₃) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    P.real E ≤ (incoming D y i 0 10).real {s | u.1 s < 4*a} +
      (b₀ * total D y A i 0 + b₁ * total D y A i 1 + b₂ * total D y A i 2 +
        b₃ * (L2 D A (error B ℓ y A) * L2 D A (number y i))) :=
  (Maximal.localized reg p l pa j).trans <| add_le_add le_rfl
    (norm_bound reg m.measurableSet i q (error_meas y m.measurableSet c)
      (error_nonneg _ _ _ _) (error_lp reg m y c)
      (mismatch_le B ℓ y i) (Maximal.cost_integrable reg l a) b)

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
