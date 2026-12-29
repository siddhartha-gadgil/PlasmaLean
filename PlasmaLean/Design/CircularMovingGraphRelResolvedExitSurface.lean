/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitAverage

/-! # Instantaneous positive variation on a protected region -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
open SurfaceExit
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
include h

theorem weighted_instantaneous {t : ℝ} (ht : t ∈ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (c : ContDiff ℝ 2 X) (u : frontier A ⊆ X '' angularCell) (p : 0 < δ)
    (q : thickening δ A ⊆ protectedSI v W w Λ) (D : Set Space) (i : Fin 4)
    {f : Gross.Tree.Kinetic.State → ℝ≥0∞} (m : Measurable f)
    {a : ℝ} (b : ∀ z, (∫⁻ v, f (t,z,v) ∂Gross.phase x i t) =
      ‖fderiv ℝ (fraction δ A) z‖ₑ * ENNReal.ofReal a)
    (g : ∀ z, fderiv ℝ (fraction δ A) z = 0 → ∀ v, f (t,z,v) = 0) :
    (∫⁻ s, f s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      ENNReal.ofReal (Gross.area X * a) := by
  have n : 0 ≤ Gross.area X := integral_nonneg fun _ => norm_nonneg _
  rw [Crossing.snapshot _ _ _ _ m,ENNReal.ofReal_mul n]
  refine le_trans ?_ (mul_le_mul_left (SurfaceExit.area o k p c u) (ENNReal.ofReal a))
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono' Measure.restrict_le_self ?_
  intro z
  dsimp only
  by_cases j : z ∈ thickening δ A
  · rw [r.phase_quiet h ht (q j) i,b]
  simp only [g z (fderiv_off p o.measurableSet j),lintegral_zero,zero_le]

theorem surface_instantaneous {t : ℝ} (ht : t ∈ I)
    (o : IsOpen A) (k : Bornology.IsBounded A)
    (c : ContDiff ℝ 2 X) (u : frontier A ⊆ X '' angularCell) (p : 0 < δ)
    (q : thickening δ A ⊆ protectedSI v W w Λ) (D : Set Space) (i : Fin 4) :
    (∫⁻ s, SurfaceExit.charge i (fraction δ A) s ∂Gross.Tree.Kinetic.sample D r.system i t) ≤
      ENNReal.ofReal (Gross.area X *
        (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4)) := by
  have g : ContDiff ℝ 1 (fraction δ A) := (smooth_fraction k p).of_le (by norm_num)
  refine r.weighted_instantaneous h ht o k c u p q D i
    (SurfaceExit.charge_meas g) (expected_charge x ht i _) ?_
  intro z j v
  simp [SurfaceExit.charge,SurfaceExit.cost,j]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
