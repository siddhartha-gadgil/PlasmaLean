/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragCounts

/-! # Preserving a strict contrast under mixing and count errors -/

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

/-- True two-channel drag readings at an arbitrary common scale. -/
structure Gap (l h : ℝ) : Prop where
  nn : 0 ≤ h
  strict : 0.244 * h < 0.675 * (l - h)

variable {k l h L H : ℝ}

theorem Gap.scale (g : Gap l h) (p : 0 < k) : Gap (k*l) (k*h) :=
  ⟨mul_nonneg p.le g.nn,by linarith only [mul_lt_mul_of_pos_left g.strict p]⟩

theorem Gap.measured (g : Gap l h) (p : Relative 0.07 l L) (q : Relative 0.07 h H) :
    1.180 * H < L := by
  linarith only [g.nn,g.strict,p.bounds.1,q.bounds.2]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

theorem positive_integral (p : 0 < μ univ) (i : Integrable f μ)
    (a : ∀ᵐ x ∂μ, 0 < f x) : 0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (a.mono fun _ h => h.le) i).mpr
  exact p.trans_le (measure_mono_ae (a.mono fun _ h _ => h.ne'))

/-- Mixing includes the physical variables, emission direction, and
spatial averaging. There is no common critical energy requirement across marks. -/
theorem aggregate (p : 0 < μ univ) (i : Integrable f μ) (j : Integrable g μ)
    (a : ∀ᵐ x ∂μ, Gap (f x) (g x)) :
    Gap (∫ x, f x ∂μ) (∫ x, g x ∂μ) := by
  refine ⟨integral_nonneg_of_ae (a.mono fun _ h => h.nn), ?_⟩
  have r := positive_integral p (((i.sub j).const_mul 0.675).sub (j.const_mul 0.244))
    (a.mono fun _ h => sub_pos.mpr h.strict)
  change 0 < ∫ x, 0.675 * (f x - g x) - 0.244 * g x ∂μ at r
  have z : Integrable (fun x => 0.675 * (f x - g x)) μ := (i.sub j).const_mul _
  rw [integral_sub z (j.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub i j] at r
  exact sub_pos.mp r

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
