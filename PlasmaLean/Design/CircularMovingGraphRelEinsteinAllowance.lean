/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinWarm

/-! # A 0.65 keV initial radiation allowance in the measured ledger -/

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

open Bath.Burn.Rel.Einstein Grey

variable {h : PulseHistory 10} {w : ℝ}

/-- The largest admitted charge here is 1.3 percent of the original
startup. The full preparation loss remains paid under this convention. -/
structure Allowance (h : PulseHistory 10) (w : ℝ) : Prop where
  nonnegative : 0 ≤ w
  ceiling : 1000*w ≤ 13*(h.startupAbsorbed : ℝ)
  paid : 0 < (h.startupAbsorbed : ℝ)
  zero_aux : ∀ t ∈ Retain.I, (h.volume 1).aux.total t = 0

namespace Allowance

variable (s : Allowance h w)
include s

theorem input {t : ℝ} (ht : t ∈ Retain.I) :
    0 < inputAt (addDebit h w s.nonnegative) t := by
  change 0 < (h.startupAbsorbed : ℝ) + w + (h.volume 1).aux.total t
  rw [s.zero_aux t ht,add_zero]
  exact add_pos_of_pos_of_nonneg s.paid s.nonnegative

theorem prefix_gain {t : ℝ} (ht : t ∈ Retain.I) (release : ℝ) :
    release / inputAt (addDebit h w s.nonnegative) t =
      release / inputAt h t * correction h w := by
  change release / ((h.startupAbsorbed : ℝ) + w + (h.volume 1).aux.total t) = _
  rw [inputAt,correction,s.zero_aux t ht,add_zero,add_zero]
  exact (div_mul_div_cancel₀ s.paid.ne').symm

theorem factor : 1000/1013 ≤ correction h w :=
  (le_div_iff₀ (add_pos_of_pos_of_nonneg s.paid s.nonnegative)).mpr
    (by linarith only [s.ceiling])

theorem gain {release : ℝ} (old : 16.3396 ≤ release / inputAt h 10) :
    816.98 / 50.65 ≤ release / inputAt (addDebit h w s.nonnegative) 10 := by
  rw [s.prefix_gain (by norm_num [Retain.I])]
  exact le_trans (by norm_num)
    (mul_le_mul old s.factor (by norm_num) (le_trans (by norm_num) old))

theorem gain_strict {release : ℝ} (old : 16.3396 < release / inputAt h 10) :
    816.98 / 50.65 < release / inputAt (addDebit h w s.nonnegative) 10 := by
  rw [s.prefix_gain (by norm_num [Retain.I])]
  have l := mul_lt_mul_of_pos_right old (lt_of_lt_of_le (by norm_num) s.factor)
  exact lt_of_le_of_lt (le_trans (by norm_num)
    (mul_le_mul_of_nonneg_left s.factor (by norm_num))) l

end Allowance

/-- A linear normalization to use the measured launch profiles. This
is an equality of the actual integrals over every region. -/
theorem debit_normalize (S D : Set Space) (q : ℝ) :
    debit S (fun _ => q) D = 6.5 * debit S (fun _ => q / 6.5) D := by
  unfold debit
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold photonDensity
  by_cases a : z ∈ S
  · rw [indicator_of_mem a,indicator_of_mem a]
    ring
  rw [indicator_of_notMem a,indicator_of_notMem a]
  ring

/-- If the startup stays fixed, at least 0.034 keV per electron
remains for preparation losses after paying the full photon stock. -/
theorem normalized_residual {n lab cost : ℝ} (j : Split n lab cost) :
    0.034*Fusion.keV*n ≤ residual n lab (6.5*cost) := by
  unfold residual
  linarith only [j.lab_bound,j.cap]

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
