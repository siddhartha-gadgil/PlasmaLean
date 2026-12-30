/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDensity

/-! # Disintegrating the strip error against the actual spacetime inventory -/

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

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

theorem projection (reg : Cuts.Regular D) (m : MeasurableSet A)
    (y : SI.System W) (i : Fin 4) (f : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (pull A F z) ∂occupied D y i 0 10) =
      ∫⁻ z, ENNReal.ofReal (F z * number y i z) ∂slab D A := by
  have n := (pull_meas m f).ennreal_ofReal
  have b : Measurable (fun z => ENNReal.ofReal (F z * number y i z)) :=
    (f.mul (number_meas y i)).ennreal_ofReal
  rw [Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg _ _ n,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10) (μ:=volume)),slab,
    lintegral_prod _ b.aemeasurable]
  apply lintegral_congr
  intro t
  rw [Crossing.snapshot _ _ _ _ n,← Measure.restrict_restrict m,
    ← lintegral_indicator m]
  apply lintegral_congr
  intro x
  by_cases k : x ∈ A
  · simp only [pull,keep,k,↓reduceIte,indicator_of_mem,lintegral_const,phase_mass]
    rw [ENNReal.ofReal_mul' (number_nonneg _ _ _)]
  simp [pull,keep,k]

theorem pull_nonneg (A : Set Space) (n : ∀ z, 0 ≤ F z) (s : Gross.Tree.Kinetic.State) :
    0 ≤ pull A F s := by
  simp only [pull,keep]
  split
  · exact n _
  exact le_rfl

theorem pull_int (reg : Cuts.Regular D) (m : MeasurableSet A) (y : SI.System W)
    (i : Fin 4) (f : Measurable F) (n : ∀ z, 0 ≤ F z)
    (k : Integrable (fun z => F z * number y i z) (slab D A)) :
    Integrable (pull A F) (occupied D y i 0 10) := by
  refine ⟨(pull_meas m f).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (pull_nonneg A n))).mpr ?_⟩
  rw [projection reg m y i f]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z =>
    mul_nonneg (n z) (number_nonneg _ _ z))).mp k.2

theorem pull_integral (reg : Cuts.Regular D) (m : MeasurableSet A) (y : SI.System W)
    (i : Fin 4) (f : Measurable F) (n : ∀ z, 0 ≤ F z) :
    (∫ s, pull A F s ∂occupied D y i 0 10) =
      ∫ z, F z * number y i z ∂slab D A := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (pull_nonneg A n))
    (pull_meas m f).aestronglyMeasurable,projection reg m y i f,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z =>
      mul_nonneg (n z) (number_nonneg _ _ z)) (f.mul (number_meas y i)).aestronglyMeasurable]

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
