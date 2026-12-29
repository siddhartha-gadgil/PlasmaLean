/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragReadings

/-! # Jointly resolved spatial signals and an integrable bound -/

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

variable {k y : ℝ} {E : Space → Draw → ℝ → ℝ}

/-- Joint measurability permits detector errors that depend on location,
birth mark and age. -/
def Resolved (E : Space → Draw → ℝ → ℝ) :=
  Measurable (fun p : (Space × Draw) × ℝ => E p.1.1 p.1.2 p.2)

theorem signal_measurable (h : Resolved E) :
    Measurable (fun w => signal z k t y (E w)) := by
  have g : Measurable (Function.uncurry (fun p : Space × Draw =>
      births z (t/k) p.2)) := by
    change Measurable (Function.uncurry (births z (t/k)) ∘
      (fun p : (Space × Draw) × ℝ => (p.1.2,p.2)))
    exact (measurable_births (t:=t/k) z).comp (measurable_fst.snd.prodMk measurable_snd)
  have m := count_measurable (t:=t/k) (y:=y) (E:=fun p : Space × Draw => E p.1 p.2) g h
  exact measurable_const.mul
    (m.stronglyMeasurable.integral_prod_right' (ν:=marks a c)).measurable

def ceiling (a : Preparation) (c N k t : ℝ) :=
  ‖10^20 * (k⁻¹ * N)‖ * (volume.real (Ico 0 (t/k)) * (marks a c).real univ)

theorem signal_bound {E : Draw → ℝ → ℝ} (r : t/k ≤ 10) {τ d : ℝ}
    (h : Detector (μ:=marks a c) τ d (t/k) (birthK a) E) :
    ‖signal z k t y E‖ ≤ ceiling a c N k t := by
  have j := birth_profiles z r
  unfold signal ceiling
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_comm,← smul_eq_mul,← integral_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (j.finite h).norm (integrable_const _) ?_)
  filter_upwards [h.accurate,j.valid] with x q f
  simpa only [mul_one] using count_abs_le (y:=y) f.1 q.measurable f.2

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
