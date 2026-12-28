/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticNecessary
public import PlasmaLean.Design.CircularShellFluxLift

/-! # A local ambient lift at every embedded torus point -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

/-- A local left inverse on a surface patch, differentiable in the
ambient variables. -/
theorem lift_patch {A b : ℝ → ℝ → ℝ} (o : EmbeddedTorus A b) (q : AnglePoint) :
    ∃ H : Space → AnglePoint, H (torusMap A b q) = q ∧
      DifferentiableAt ℝ H (torusMap A b q) ∧
      ∀ᶠ w in 𝓝 (torusMap A b q), w ∈ range (torusMap A b) →
        torusMap A b (H w) = w := by
  let K := torusMap A b
  have ck : ContDiff ℝ 2 K := o.toPeriodicC2Torus.contDiff_torusMap
  let D := fderiv ℝ K q
  obtain ⟨S,hS⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (o.immersion q))
  let L := S.toContinuousLinearMap
  let F := L ∘ K
  let E := ContinuousLinearEquiv.refl ℝ Plane
  have cf : ContDiffAt ℝ 2 F q := (L.contDiff.comp ck).contDiffAt
  have df : HasFDerivAt F (E : Plane →L[ℝ] Plane) q := by
    have e : L.comp D = (E : Plane →L[ℝ] Plane) := by
      apply ContinuousLinearMap.ext
      intro u
      exact DFunLike.congr_fun hS u
    rw [← e]
    exact L.hasFDerivAt.comp q (ck.differentiable (by norm_num) q).hasFDerivAt
  have n : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let G := cf.localInverse df n
  have dg : DifferentiableAt ℝ G (F q) := (cf.to_localInverse df n).differentiableAt n
  have left : ∀ᶠ y in 𝓝 q, G (F y) = y := (cf.hasStrictFDerivAt df n).eventually_left_inverse
  refine ⟨G ∘ L,left.self_of_nhds,dg.comp (K q) L.differentiableAt,?_⟩
  filter_upwards [o.patch (s := {y | G (F y) = y}) left] with u hu h
  obtain ⟨y,hy,rfl⟩ := hu h
  exact congrArg K (show G (L (K y)) = y from hy)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
