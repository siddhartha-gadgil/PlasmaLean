/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailSlices

/-! # Measured tail and residence bounds independent of the kinetic chamber -/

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
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W₀ : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W₀ S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d}

theorem entering (g : Spatial.Thermal s v.a.p b.P r.cells) (D : Set Space) (i : Fin 4) :
    incoming D s i 0 10 (large (radius i)) = 0 := by
  change (Gross.Tree.Kinetic.sample D s i 0 + created D s i) _ = 0
  rw [add_apply,launch g,creation g,add_zero]

theorem incoming_support (g : Spatial.Thermal s v.a.p b.P r.cells) (D : Set Space) (i : Fin 4) :
    ∀ᵐ z ∂incoming D s i 0 10, ‖z.2.2‖ ≤ radius i := by
  rw [ae_iff]
  exact measure_mono_null (fun _ h => lt_of_not_ge h) (entering g D i)

theorem incoming_moment (g : Spatial.Thermal s v.a.p b.P r.cells)
    (a : Cuts.Regular D) (i : Fin 4) :
    (∫ z, ‖z.2.2‖^2 ∂incoming D s i 0 10) ≤
      (radius i)^2 * (incoming D s i 0 10).real univ := by
  have := incoming_finite a s i 0 10
  refine (integral_mono_ae (incoming_int a s i) (integrable_const ((radius i)^2)) ?_).trans_eq ?_
  · filter_upwards [incoming_support g D i] with z e
    exact pow_le_pow_left₀ (norm_nonneg _) e _
  rw [integral_const,smul_eq_mul,mul_comm]

/-- All entries, including those created inside the disturbed layers, have
the original thermal momentum bounds. The cost of an excursion above these
radii is entirely electric. -/
theorem measured (g : Spatial.Thermal s v.a.p b.P r.cells) (a : Cuts.Regular D)
    (p : Dynamics D s i P) {B : ℝ} (v : 0 < B) :
    P.real (high (radius i+B)) ≤ expenditure D s i / B^2 ∧
    (occupied D s i 0 10).real (large (radius i+B)) ≤ 10 * (expenditure D s i / B^2) ∧
    (∫ z, ‖z.2.2‖^2 ∂occupied D s i 0 10) ≤
      20 * ((radius i)^2 * (incoming D s i 0 10).real univ + expenditure D s i) := by
  have h := high_le a p (radius i) v
  have z : (incoming D s i 0 10).real (large (radius i)) = 0 := by
    rw [Measure.real,entering g,ENNReal.toReal_zero]
  rw [z,zero_add] at h
  exact ⟨h,(high_time a p.toProcess _).trans (mul_le_mul_of_nonneg_left h (by norm_num)),
    (moment_occupation a p).trans
      (mul_le_mul_of_nonneg_left (add_le_add (incoming_moment g a i) le_rfl) (by norm_num))⟩

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
