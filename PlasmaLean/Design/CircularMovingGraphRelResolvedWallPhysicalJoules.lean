/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalTotal

/-! # First-contact energy on the physical observations -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

variable {r : Measurement d} {s : SI.System univ} {δ γ θ R : ℝ}
variable {Q : Fin 4 → Measure Book}

theorem entry_cap (d : BalancedPulse b W S w Λ L F hi rate) (i : Fin 4) :
    WallTail.radius i ≤ L := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := b.compatible
  have z : WallTail.radius i ≤ 215000 := by
    fin_cases i <;> norm_num [WallTail.radius]
  exact z.trans ((le_max_left _ _).trans (h.trans d.room.le))

theorem Global.incoming_cap (g : Global r s) (D : Set Space) (i : Fin 4) :
    ∀ᵐ z ∂incoming D s i 0 10, ‖z.2.2‖ ≤ L :=
  (WallTail.incoming_support g.thermal D i).mono fun _ h => h.trans (entry_cap d i)

theorem Observed.carried (h : Observed r R s Q) (o : IsClosed U) :
    WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * impact Q U (count x J ε w Λ S) := by
  have q (i : Fin 4) : Process (domain b.R Λ) s i (Q i) :=
    (h.brownian i).choose_spec.toProcess
  exact WallArrival.specific_le (count_pos r).le q (regular _ _)
    (h.free.support (regular _ _)) (h.free.incoming_cap _) o (aperture d).le

/-- At every closed target, the thermal kinetic energy at first visit
per launch electron decays quadratically as the common scattering floor
increases. Includes tangential contacts and records born on the target.
No assumption about absorption at the target is made. -/
theorem Observed.joules (h : Observed r R s Q) (n : ∀ j, 0 ≤ α j)
    (pg : 0 < γ) (fl : Floor γ α) (pos : 0 < δ) (o : IsClosed U)
    (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * quadraticCost b S w Λ L δ / γ ^ 2 := by
  rw [mul_div_assoc]
  exact (h.carried o).trans (mul_le_mul_of_nonneg_left (h.decay n pg fl pos sep)
    (mul_nonneg (by norm_num [Fusion.keV]) (aperture d).le))

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
