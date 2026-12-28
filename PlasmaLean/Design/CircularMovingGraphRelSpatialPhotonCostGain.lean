/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostRecord

/-! # Charging the full photon stock in addition to preparation -/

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

/-- Alternative conservative convention. Keep *all* the preparation
loss and charge the photons once at startup. The observed rates,
prefix integrals, plant draw and gross output stay fixed. -/
def addDebit (h : PulseHistory 10) (cost : ℝ) (p : 0 ≤ cost) : PulseHistory 10 :=
  { h with startupAbsorbed := ⟨(h.startupAbsorbed : ℝ) + cost,
      add_nonneg h.startupAbsorbed.coe_nonneg p⟩ }

/-- Absorbed input charged on the prefix ending at t. -/
def inputAt (h : PulseHistory 10) (t : ℝ) : ℝ :=
  (h.startupAbsorbed : ℝ) + (h.volume 1).aux.total t

/-- Changing only the startup entry may be applied to either
the calibrated release or the literal mass-defect release. -/
def correction (h : PulseHistory 10) (cost : ℝ) : ℝ :=
  (h.startupAbsorbed : ℝ) / ((h.startupAbsorbed : ℝ) + cost)

structure Surcharge (h : PulseHistory 10) (cost : ℝ) : Prop where
  nonnegative : 0 ≤ cost
  ceiling : 500*cost ≤ (h.startupAbsorbed : ℝ)
  paid : 0 < (h.startupAbsorbed : ℝ)
  zero_aux : ∀ t ∈ Retain.I, (h.volume 1).aux.total t = 0

namespace Surcharge

variable {h : PulseHistory 10} {cost t : ℝ} (s : Surcharge h cost)

include s

theorem base_pos (ht : t ∈ Retain.I) : 0 < inputAt h t := by
  rw [inputAt,s.zero_aux t ht,add_zero]
  exact s.paid

theorem revised_pos (ht : t ∈ Retain.I) :
    0 < inputAt (addDebit h cost s.nonnegative) t := by
  change 0 < (h.startupAbsorbed : ℝ) + cost + (h.volume 1).aux.total t
  rw [s.zero_aux t ht,add_zero]
  exact add_pos_of_pos_of_nonneg s.paid s.nonnegative

theorem factor : correction h cost ∈ Icc (500/501) 1 := by
  have p := add_pos_of_pos_of_nonneg s.paid s.nonnegative
  exact ⟨(le_div_iff₀ p).mpr (by linarith only [s.ceiling]),
    (div_le_one p).mpr (le_add_of_nonneg_right s.nonnegative)⟩

/-- Every prefix pays the full initial stock exactly once, also at t = 0.
The identity is uniform in the choice of cumulative release. -/
theorem prefix_gain (ht : t ∈ Retain.I) (release : ℝ) :
    release / inputAt (addDebit h cost s.nonnegative) t =
      release / inputAt h t * correction h cost := by
  change release / ((h.startupAbsorbed : ℝ) + cost + (h.volume 1).aux.total t) = _
  rw [inputAt,correction,s.zero_aux t ht,add_zero,add_zero]
  exact (div_mul_div_cancel₀ s.paid.ne').symm

theorem gain {release : ℝ} (old : 16.3396 ≤ release / inputAt h 10) :
    816.98 / 50.1 ≤ release / inputAt (addDebit h cost s.nonnegative) 10 := by
  rw [s.prefix_gain (by norm_num [Retain.I])]
  have l := mul_le_mul old s.factor.1 (by norm_num) (le_trans (by norm_num) old)
  exact le_trans (by norm_num) l

theorem gain_strict {release : ℝ} (old : 16.3396 < release / inputAt h 10) :
    816.98 / 50.1 < release / inputAt (addDebit h cost s.nonnegative) 10 := by
  rw [s.prefix_gain (by norm_num [Retain.I])]
  have l := mul_lt_mul_of_pos_right old (lt_of_lt_of_le (by norm_num) s.factor.1)
  exact lt_of_le_of_lt (le_trans (by norm_num)
    (mul_le_mul_of_nonneg_left s.factor.1 (by norm_num))) l

end Surcharge

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
