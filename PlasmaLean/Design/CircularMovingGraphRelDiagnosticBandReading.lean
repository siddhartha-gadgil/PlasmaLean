/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandThroughput

/-! # Detection against the actual age and birth spectrum -/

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

namespace BandPass


open Drag

variable {a : Preparation} {c N k t σ j l h u : ℝ} (z : Zone a c N)
    {q : ℝ → ℝ} (r : Throughput l h u q)

/-- Number per cubic metre with a specified energy response. -/
def reading (k t σ j : ℝ) (q : ℝ → ℝ) : ℝ :=
  (10^20 * (k⁻¹ * N)) *
    ∫ x, accepted (t/k) q (Drag.energy σ j (birthK a x)) (births z (t/k) x) ∂marks a c

include r

theorem reading_integrable (s : t ≤ 10) :
    Integrable (fun x => accepted t q (Drag.energy σ j (birthK a x)) (births z t x))
      (marks a c) := by
  have b := birth_profiles z s
  have w := perfect (μ:=marks a c) (τ:=σ) (c:=j) (t:=t) (measurable_birthK (a:=a))
  have m := (b.joint.mul (r.meas.comp w.joint)).stronglyMeasurable
  apply Integrable.of_bound (m.integral_prod_right' (ν:=volume.restrict (Ico 0 t))).aestronglyMeasurable
    (volume.real (Ico 0 t))
  filter_upwards [b.valid] with x kx
  exact r.accepted_bound kx.1 kx.2

theorem reading_lower (pk : 0 < k) (s : t/k ≤ 10) :
    u * (perfect_signal z k t σ j l - perfect_signal z k t σ j h) ≤
      reading z k t σ j q := by
  have b := birth_profiles z s
  have w := perfect (μ:=marks a c) (τ:=σ) (c:=j) (t:=t/k) (measurable_birthK (a:=a))
  have dn : 0 < N := (by norm_num : (0:ℝ) < 0.9).trans_le z.density.1
  rw [reading,perfect_signal,perfect_signal,Drag.signal,Drag.signal,← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_sub (b.finite (y:=l) w) (b.finite (y:=h) w),← integral_const_mul]
  refine integral_mono_ae (((b.finite (y:=l) w).sub (b.finite (y:=h) w)).const_mul _)
    (reading_integrable z r s) ?_
  filter_upwards [b.valid,w.accurate] with x d e
  exact r.accepted_lower d.1 e.measurable

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
