/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragAgeBound

/-! # Lower occupancy at each homogeneous physical density -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

variable {k τ d l h : ℝ}

/-- The physical time in the band is k times the nominal crossing
duration. The right side is the difference of exact-energy counts. -/
theorem density_lower (pk : 0 < k) (p : 0 < τ) (q : 0 < d)
    (r : 0 < l) (s : l < h) (j : h ≤ 1700)
    (u : t/k ∈ Icc (τ * cross d 6100 l) 10) :
    (k * (τ * cross d h l)) * source z k t 0 ≤
      perfect_signal z k t τ d l - perfect_signal z k t τ d h := by
  have v : t/k-0/k ∈ Icc 0 10 := by
    rw [zero_div,sub_zero]
    exact ⟨(mul_pos p (cross_pos q r (by linarith only [s,j]))).le.trans u.1,u.2⟩
  have dn : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  rw [source,births_rate z v,zero_div,sub_zero]
  unfold perfect_signal signal
  rw [← mul_sub]
  apply le_trans _ (mul_le_mul_of_nonneg_left (age_bound z p q r s j u)
    (by positivity : 0 ≤ 10^20 * (k⁻¹ * N)))
  exact le_of_eq (by field_simp)

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
