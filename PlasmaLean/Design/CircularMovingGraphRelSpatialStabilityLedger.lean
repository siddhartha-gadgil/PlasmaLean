/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTilt

/-! # A fixed-isotope inventory obstruction at every scale -/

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


open Rel.Transfer Cuts Contract Burn.Operating

variable {δ : ℝ} {W : Set Space} {s : SI.System W}
    {b : Calibrated} {P : Parameters} {u : ℝ → Space → Cell}
    {U : ℝ → Set Space} {h : PulseHistory 10} {bulk : ℝ → ℝ → ℝ}

/-- Any physical SI reading of an isotope-tilted launch has the
same skew on every spatial cut. No geometric resizing can remove it. -/
theorem recorded_skew (th : Spatial.Thermal s b P u)
    (a : ∀ᵐ x, Split δ (u 0 x))
    (m : Recorded U (Operation.input s b P u).state.signals bulk h)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    ((h.volume r).species .deuterium).inventory 0 =
        (1+δ)/2 * ((h.volume r).species .electron).inventory 0 ∧
    ((h.volume r).species .tritium).inventory 0 =
        (1-δ)/2 * ((h.volume r).species .electron).inventory 0 := by
  have q : QuasiMeasurePreserving (fun z : Space => SI.light⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  have t : (0:ℝ) ∈ Retain.I := by constructor <;> norm_num
  have read (i) : ((h.volume r).species i).inventory 0 =
      ∫ z in U r, (10:ℝ)^20 * rawCount (u 0 (SI.light⁻¹ • z))
        (position i).castSucc.castSucc := by
    rw [m.particles r hr 0 t i]
    exact integral_congr_ae (ae_of_all _ fun z => Operation.number th _ _ _)
  rw [read,read,read,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (q.ae a)] with z hz
    exact (congrArg ((10:ℝ)^20 * ·) hz.1).trans (mul_left_comm ..)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (q.ae a)] with z hz
  exact (congrArg ((10:ℝ)^20 * ·) hz.2).trans (mul_left_comm ..)

/-- The existing ledger requires exactly matching initial fuel
inventories. The contradiction applies even when the count used to
budget the launch is allowed to change. -/
theorem ledger_obstruction (p : 0 < δ) (th : Spatial.Thermal s b P u)
    (a : ∀ᵐ x, Split δ (u 0 x))
    (m : Recorded U (Operation.input s b P u).state.signals bulk h)
    (g : Geometry) {ρ : ℝ} (pr : ρ ∈ Ioc (0:ℝ) 1) :
    ¬ Retain.SpatialLedger g ρ h := by
  intro l
  have j := (recorded_skew th a m Retain.full_cut).1
  rw [l.initial,l.initial] at j
  change 1/2*g.count ρ = (1+δ)/2*(1*g.count ρ) at j
  linarith only [j,mul_pos p (Retain.design_count_pos g pr)]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
