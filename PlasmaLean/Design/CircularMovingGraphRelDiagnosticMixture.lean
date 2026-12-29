/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticInventory

/-! # An observation volume can span the two protected zones -/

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

variable {k t F r G s : ℝ}

/-- The rate-weighted average over two regions satisfies the same
bounds. The observation may miss either region entirely. -/
theorem Band.mix (e : Band k t F r) (d : Band k t G s) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (p : 0 < u + v) :
    Band k t (u*F + v*G) (u*r + v*s) := by
  have m : 0 < u*r + v*s := by
    rcases hu.eq_or_lt with h|h
    · rw [← h,zero_add] at p
      rw [← h,zero_mul,zero_add]
      exact mul_pos p d.pos
    exact add_pos_of_pos_of_nonneg (mul_pos h e.pos) (mul_nonneg hv d.pos.le)
  refine ⟨m,(le_div_iff₀ m).mpr ?_,(div_le_iff₀ m).mpr ?_⟩
  · rw [mul_add,mul_left_comm _ u,mul_left_comm _ v]
    exact add_le_add (mul_le_mul_of_nonneg_left ((le_div_iff₀ e.pos).mp e.bounds.1) hu)
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ d.pos).mp d.bounds.1) hv)
  rw [mul_add,mul_left_comm _ u,mul_left_comm _ v]
  exact add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ e.pos).mp e.bounds.2) hu)
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ d.pos).mp d.bounds.2) hv)

theorem mixture {b : Calibrated} {P : Parameters}
    {f : Space → ReactionLaw.Phase} {D A : Set Space} {x y : ReactionLaw.Phase}
    (e : Band k t (helium x) (production k b P x))
    (d : Band k t (helium y) (production k b P y))
    (m : 0 < volume.real D) (h : MeasurableSet A)
    (eq : ∀ᵐ w ∂volume.restrict D, (w ∈ A → f w = x) ∧ (w ∉ A → f w = y)) :
    Band k t (∫ w in D, helium (f w)) (∫ w in D, production k b P (f w)) := by
  classical
  have a : volume D ≠ ⊤ := (ENNReal.toReal_pos_iff.mp m).2.ne
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr a
  have z (g : ReactionLaw.Phase → ℝ) :
      (∫ w in D, g (f w)) = volume.real (D ∩ A) * g x + volume.real (D \ A) * g y := by
    have u : (fun w => g (f w)) =ᵐ[volume.restrict D]
        A.piecewise (fun _ => g x) (fun _ => g y) := by
      filter_upwards [eq] with w ew
      by_cases hz : w ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hz,ew.1 hz]
      rw [piecewise_eq_of_notMem _ _ _ hz,ew.2 hz]
    rw [integral_congr_ae u,integral_piecewise h (integrableOn_const (by finiteness))
        (integrableOn_const (by finiteness)),Measure.restrict_restrict h,
      Measure.restrict_restrict h.compl,inter_comm A D,inter_comm Aᶜ D,
      ← Set.sdiff_eq,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  rw [z helium,z (production k b P)]
  exact e.mix d measureReal_nonneg measureReal_nonneg
    (by rw [measureReal_inter_add_sdiff h a]; exact m)

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
