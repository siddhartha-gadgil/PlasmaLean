/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragSource

/-! # The pulse rate is the marginal of the age-resolved drag source -/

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

theorem births_rate {u : ℝ} (h : t-u ∈ Icc 0 10) :
    (∫ x, births z t x u ∂marks a c) = (Kernel.rates z.fit a.ht z.d).rate (t-u) := by
  have s := event_source z.d (outAlpha_measurable a.θ)
  have i : Integrable (fun x => births z t x u) (trials a.ht) :=
    Integrable.of_bound (s.meas (t-u)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (births_cap z t u x).1]
        exact (births_cap z t u x).2)
  rw [births_eq]
  unfold trials at i ⊢
  rw [integral_prod _ i]
  change _ = eventRate (Kernel.law a.ht) (Kernel.law a.ht) (0.01*N)
    (Kernel.kernel c a.θ) z.u z.v (t-u)
  unfold eventRate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [births,birthWeight,watch_eq h,Bath.Burn.events]

include z in
theorem marks_positive : 0 < marks a c univ := by
  have h : (0:ℝ)-0 ∈ Icc 0 10 := by norm_num
  have v : 0 < ∫ x, births z 0 x 0 ∂marks a c := by
    rw [births_rate z h]
    exact rate_pos z.d h
  by_contra! k
  have f := Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp k)
  simp [f] at v

/-- The same lab-frame alpha energy as in the product support theorem. -/
def birthK (a : Preparation) (x : Draw) :=
  kineticTest Collision.A (outAlpha a.θ x.1 x.2)

theorem measurable_birthK : Measurable (birthK a) :=
  (kinetic_meas Collision.A).comp (outAlpha_measurable _)

include z in
theorem support_birthK : ∀ᵐ x ∂marks a c, birthK a x ∈ Ioo 1700 6100 := by
  filter_upwards [ae_restrict_mem (μ:=trials a.ht) (measurable_active z)] with x k
  exact (alphaU_bounds (by linarith [a.ht.1] : 0 < a.θ)
    (show Kernel.kernel c a.θ x.1 ≠ 0 from k) (v:=x.2) (by simp)).1

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
