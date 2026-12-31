/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionReadings

/-! # Measured self-field energy and its linear and quadratic increments -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


/-- Energy in the spatially varying magnetic field after subtraction of
the prescribed external background, in joules. -/
def selfJoules (r : Physical d L hi α K) (t : ℝ) :=
  ε * SI.light^2 / 2 * ∫ z, ‖r.system.B t z - background d z‖^2

theorem self_mem (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10) :
    MemLp (r.system.B t - background d) 2 volume := by
  refine (scale_read (A:=actual r t) (q:=magneticUnit ε) (P:=readB) ?_).1
  filter_upwards [r.fields t i] with z p
  rw [Pi.sub_apply,p.2,background,smul_add,add_sub_cancel_right]
  rfl

theorem split_square {f g : Space → Space} (h : MemLp f 2 volume) (i : MemLp g 2 volume) :
    (∫ z, ‖g z‖^2) - (∫ z, ‖f z‖^2) =
      -(2 * ∫ z, ⟪f z - g z,g z⟫) - ∫ z, ‖f z - g z‖^2 := by
  have y (a : Space → Space) (b : MemLp a 2 volume) : Integrable (fun z => ‖a z‖^2) :=
    (memLp_two_iff_integrable_sq_norm b.aestronglyMeasurable).mp b
  have j : (∫ z, ‖f z‖^2 - ‖g z‖^2 - ‖f z - g z‖^2) = 2 * ∫ z, ⟪f z - g z,g z⟫ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq]
    ring
  have u : Integrable (fun z => ‖f z‖^2 - ‖g z‖^2) := (y _ h).sub (y _ i)
  have v : Integrable (fun z => ‖f z - g z‖^2) := y _ (h.sub i)
  rw [integral_sub u v,integral_sub (y _ h) (y _ i)] at j
  linarith only [j]

theorem self_balance (r : Physical d L hi α K) (i : t ∈ Ioc (0:ℝ) 10) :
    selfJoules r 0 - selfJoules r t =
      pressureUnit * SI.light^3 * magneticCross r t * t^2 -
        ε * SI.light^2 / 2 * ∫ z, ‖r.system.B t z - r.system.B 0 z‖^2 := by
  have h := split_square (self_mem r (Ioc_subset_Icc_self i)) (self_mem r (t:=0) (by norm_num))
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right] at h
  have pe := permittivity d
  have pu : 0 < pressureUnit := by norm_num [pressureUnit,Fusion.keV]
  have j : magneticUnit ε ^ 2 = pressureUnit/ε/SI.light^2 := by
    rw [magneticUnit,div_pow,show electricUnit ε ^ 2 = pressureUnit/ε from Real.sq_sqrt (div_pos pu pe).le]
  rw [selfJoules,selfJoules,← mul_sub,h,magneticCross,j]
  have := light_pos
  have := i.1
  field_simp

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
