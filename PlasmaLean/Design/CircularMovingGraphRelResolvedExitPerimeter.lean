/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitBudget
public import TauCeti.Analysis.BoundedVariation.Convolution
public import TauCeti.Analysis.BoundedVariation.FrontierCriterion
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatIsoperimetric

/-! # A sharp area bound for the mollified measuring region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open TauCeti ContinuousLinearMap
open scoped Convolution
open Mollifier

theorem fraction_eq (m : MeasurableSet A) (δ : ℝ) :
    (Mollifier.density δ ⋆[lsmul ℝ ℝ, volume] (A.indicator 1)) = fraction δ A := by
  funext x
  rw [convolution_eq_swap]
  change (∫ z, Mollifier.density δ (x-z) • (A.indicator (1 : Space → ℝ)) z) =
    ∫ z in A, Mollifier.density δ (x-z)
  rw [← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ A <;> simp [h]

theorem perimeter (o : IsOpen A) (k : Bornology.IsBounded A) (p : 0 < δ) :
    (∫⁻ z, ‖fderiv ℝ (fraction δ A) z‖ₑ) ≤ TauCeti.perimeter volume ⊤ A := by
  have l : Integrable (Mollifier.density δ) volume :=
    (Mollifier.smooth _).continuous.integrable_of_hasCompactSupport (Mollifier.compact p)
  have a : (∫⁻ x, ‖Mollifier.density δ x‖ₑ) = 1 := by
    simp_rw [Real.eNorm_of_nonneg (Mollifier.nonneg p _)]
    rw [← ofReal_integral_eq_lintegral_ofReal l (.of_forall (Mollifier.nonneg p)),
      probability p,ENNReal.ofReal_one]
  have u : LocallyIntegrable (A.indicator (1 : Space → ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator o.measurableSet
  have j := totalVariationOn_convolution_le (Ω:=⊤) (Ω':=⊤) l
    (Mollifier.compact p) (u.locallyIntegrableOn _) (fun _ _ _ _ => trivial)
  have f : ContDiff ℝ 1 (fraction δ A) := (smooth_fraction k p).of_le (by norm_num)
  rw [a,one_mul,fraction_eq o.measurableSet,
    f.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv,
    TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at j
  rw [TauCeti.perimeter_def]
  exact j

theorem area (o : IsOpen A) (k : Bornology.IsBounded A) (p : 0 < δ)
    {X : Gross.Angle → Space} (c : ContDiff ℝ 2 X) (u : frontier A ⊆ X '' angularCell) :
    (∫⁻ z, ‖fderiv ℝ (fraction δ A) z‖ₑ) ≤ ENNReal.ofReal (Gross.area X) := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  have a := perimeter_le_euclideanHausdorffMeasure_frontier (E:=Space)
    (by rw [dim]; norm_num) A
  rw [dim] at a
  exact (perimeter o k p).trans (a.trans ((measure_mono u).trans (CrossingSize.Shape.surface c)))

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
