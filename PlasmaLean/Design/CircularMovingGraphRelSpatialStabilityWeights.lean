/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMoment

/-! # Measurable physical momentum tests for phased SI observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract Cuts Rel.Transfer
variable {a : Rel.Kernel.Preparation} {c n t : ℝ} {x : Rel.Kernel.Zone a c n}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W : Set Space} {σ : SI.System W} {z : Space}

theorem phase_value (th : Spatial.Thermal σ a.p P u)
    (i : Fin 4) (φ : Space → ℝ) :
    (∫ p, φ p ∂SI.phase (σ.u i) t z) =
      10^20 * ∫ p, Operation.restore u t z (i.castSucc.castSucc,p)*φ p := by
  rw [SI.phase_test,PhaseMoment.cap,← integral_indicator measurableSet_ball,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [th.density i t z] with p h
  rw [indicator_smul_left]
  simp only [smul_eq_mul,← mul_assoc]
  exact congrArg (· * φ p) h.symm

theorem weight_error (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : Fin 4) {φ : Space → ℝ} {C : ℝ}
    (m : Measurable φ) (b : ∀ p, |φ p| ≤ C) (z : Space) :
    |(∫ p, φ p ∂SI.phase (σ.u i) t z) - 10^20*n*(∫ p, φ p ∂SI.population x ht i)| ≤
      (10^20*C)*‖Operation.restore u t z - (inventory x).cell t‖ := by
  have e := (inventory x).test ht i.castSucc.castSucc φ m
  rw [Operation.population x ht] at e
  rw [phase_value th,mul_assoc (10^20:ℝ) n,← e,← mul_sub,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10^20),mul_assoc]
  exact mul_le_mul_of_nonneg_left (slot_error m b ..) (by norm_num)

/-- All three SI inventory signals use the same constant. -/
theorem number_error (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : PulseSpecies) (z : Space) :
    |(σ.u (position i)).number t z - 10^20*n*x.number i t| ≤
      10^20*‖Operation.restore u t z - (inventory x).cell t‖ := by
  simpa only [integral_const,smul_eq_mul,mul_one,SI.pop_number,← SI.phase_number] using
    weight_error th ht x (position i) (measurable_const (a:=(1:ℝ)))
      (fun _ => (abs_one : |(1:ℝ)| = 1).le) z

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
