/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronJoin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronOpening

/-! # All six kinetic components with freely streaming neutrons -/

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

namespace Charged

/-- One comparison function for the whole six-slot phase law. Charged
components have an explicit angular layer at turn-on. Neutrons propagate
freely from the radial spectrum at every earlier time. -/
theorem Controlled.hybrid (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V, RadialHistory b Y V ∧ ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10, ∃ U : Species.Phase → ℝ,
        (∀ᵐ z, ∀ᵐ w ∂Species.μ, U (z,w) = r.cells t z w) ∧
        Bound (U - Ballistic.join (⇑(Y t) +
          (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
            radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))
            (Ballistic.cloud V t)) (min t η * C) := by
  obtain ⟨V,j,H,p,C,w,g⟩ := c.ballistic h f y
  obtain ⟨H',p',B,l,q⟩ := c.composite_rate h y
  refine ⟨V,j,max H H',lt_max_of_lt_left p,B+10.5*C,by positivity,?_⟩
  intro η e α n a m K r t u
  obtain ⟨Z,_,i,l⟩ := g η e α n a (fun i j =>
    (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (m i j)) r
  obtain ⟨U,v,z⟩ := q η e α n (fun i j =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (m i j)) r t u
  refine ⟨_,Ballistic.join_actual r z (l t u).1,?_⟩
  rw [mul_add]
  exact Ballistic.join_bound v (Ballistic.error_min i w.le e u)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
