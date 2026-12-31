/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixModulus
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpaceError

/-! # Rate of the charged kinetic limit at fixed physical device size -/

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

/-- The actual gated and calibrated reference admits a uniform streaming
bound for arbitrarily accurate radial trials. -/
theorem Chamber.bounded_trials (h : Chamber d L hi) : Modulus d L hi 0 := by
  have p : Λ*b.R ≤ Λ*b.R := le_rfl
  obtain ⟨P,B,r,i,_,u⟩ := regular_mesh d h.room.le hi p
  obtain ⟨C,_,m⟩ := mesh (Λ*b.R)
  obtain ⟨T,_,j⟩ := mesh_error d p r i
  exact mesh_modulus m (fun a b => j a b) (u C)

namespace Charged

/-- Inverse square root error in the minimum of the five charged rates
after the initial layer. The neutron rate remains arbitrary. -/
theorem Controlled.strong_rate (f : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc η (10:ℝ),
      ∃ F : Species.Phase → ℝ,
      Bound ((Mild.marked slots).indicator (F - ⇑(Y t))) (η*B) ∧
      ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z :=
  f.power h y h.bounded_trials

/-- Including the explicit decaying angular layer gives the same rate over
the entire ten seconds, with a second bound linear in the elapsed time. -/
theorem Controlled.composite_rate (f : Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ F : Species.Phase → ℝ,
        Bound ((Mild.marked slots).indicator
          ((F - ⇑(Y t)) - (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
            radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))) (min t η * B) ∧
        ∀ᵐ x, ∀ᵐ z ∂Species.μ, F (x,z) = r.cells t x z :=
  f.composite_of_modulus h y h.bounded_trials

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
