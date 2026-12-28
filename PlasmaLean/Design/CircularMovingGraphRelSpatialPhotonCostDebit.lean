/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostBound

/-! # Exact allocation of the 50 keV absorbed startup -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- Partition the original absorbed budget into lab kinetic energy,
photons, and the remaining preparation loss. All entries are in joules. -/
def residual (n lab cost : ℝ) := 50*Fusion.keV*n - lab - cost

structure Split (n lab cost : ℝ) : Prop where
  nonnegative : 0 ≤ n
  lab_bound : lab ≤ 49.316*Fusion.keV*n
  pos : 0 ≤ cost
  cap : cost ≤ 0.1*Fusion.keV*n

variable {n lab cost : ℝ}

theorem Split.loss (w : Split n lab cost) :
    0.584*Fusion.keV*n ≤ residual n lab cost := by
  unfold residual
  linarith only [w.lab_bound,w.cap]

theorem Split.loss_nonneg (w : Split n lab cost) : 0 ≤ residual n lab cost :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) kev_pos.le) w.nonnegative) w.loss

theorem exact_balance (n lab cost : ℝ) :
    lab + cost + residual n lab cost = 50*Fusion.keV*n := by
  unfold residual
  ring

/-- Retaining the old preparation loss separately and also spending
the photons inside the same budget would count the photons twice. -/
theorem preparation_partition (n lab cost : ℝ) :
    50*Fusion.keV*n - lab = cost + residual n lab cost := by
  unfold residual
  ring

variable {τ b c ε Λ tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

variable {D S : Set Space} {q : Space → ℝ}

/-- The launch partition holds on every finite-volume test region,
whether or not it is one of the nested measurement cuts. -/
theorem startup (a : Preload d Λ S q) (finite : volume D ≠ ⊤) :
    Split (mass D (r.input.state.signals.count .electron) 0)
      (mass D r.input.state.signals.lab 0) (debit S q D) := by
  have h := ae_restrict_of_ae (s := D) (launch_bounds r a)
  have nc := integrable_count r finite
  unfold debit Cuts.mass
  refine ⟨integral_nonneg_of_ae (h.mono fun _ w => w.1),?_,a.debit_nonneg D,?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae (integrable_lab r finite) (nc.const_mul _)
      (h.mono fun _ w => w.2.1)
  rw [← integral_const_mul]
  exact integral_mono_ae (a.integrable finite) (nc.const_mul _) (h.mono fun _ w => w.2.2)

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
