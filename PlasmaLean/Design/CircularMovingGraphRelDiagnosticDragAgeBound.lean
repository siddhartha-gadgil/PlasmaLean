/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragInterval

/-! # A source-calibrated interval count without stationarity -/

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

def perfect_signal (k t τ d y : ℝ) :=
  signal z k t y (fun x => energy τ d (birthK a x))

theorem age_bound (p : 0 < τ) (q : 0 < d) (r : 0 < l) (s : l < h)
    (j : h ≤ 1700) (u : t ∈ Icc (τ * cross d 6100 l) 10) :
    (τ * cross d h l) * (Kernel.rates z.fit a.ht z.d).rate t ≤
    (∫ x, count t l (energy τ d (birthK a x)) (births z t x) ∂marks a c) -
      (∫ x, count t h (energy τ d (birthK a x)) (births z t x) ∂marks a c) := by
  have b := birth_profiles z u.2
  have w := perfect (μ:=marks a c) (τ:=τ) (c:=d) (t:=t) (measurable_birthK (a:=a))
  have v : t-0 ∈ Icc 0 10 := by
    rw [sub_zero]
    exact ⟨(mul_pos p (cross_pos q r (by linarith only [s,j]))).le.trans u.1,u.2⟩
  have x := births_rate z v
  rw [sub_zero] at x
  rw [← x,← integral_const_mul,← integral_sub (b.finite (y:=l) w) (b.finite (y:=h) w)]
  have i : Integrable (fun x => births z t x 0) (marks a c) := by
    apply Integrable.of_bound ((event_source z.d (outAlpha_measurable a.θ)).meas
      (t-0)).aestronglyMeasurable 1
    filter_upwards with x
    change ‖births z t x 0‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (births_cap z t 0 x).1]
    exact (births_cap z t 0 x).2
  apply integral_mono_ae (i.const_mul _) ((b.finite (y:=l) w).sub (b.finite (y:=h) w))
  filter_upwards [support_birthK z,b.valid] with x m f
  exact interval_lower f.1 p q r s (j.trans_lt m.1)
    ((mul_le_mul_of_nonneg_left (cross_mono q r (by linarith only [m.1]) m.2.le) p.le).trans u.1)

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
