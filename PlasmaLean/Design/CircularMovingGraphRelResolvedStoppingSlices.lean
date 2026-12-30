/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingLimit

/-! # Disintegrating physical occupation into actual active samples -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

theorem slices (d : Regular D) (y : SI.System W) (i : Fin 4)
    (m : Measurable g) (j : Integrable g (occupied D y i 0 10)) :
    IntegrableOn (fun t => ∫ z, g z ∂sample D y i t) (Ioc (0:ℝ) 10) ∧
    (∫ z, g z ∂occupied D y i 0 10) =
      ∫ t in Ioc (0:ℝ) 10, ∫ z, g z ∂sample D y i t := by
  have := phase_finite d y i
  have e : Measurable (fun z => ENNReal.ofReal (plasma y i z)) :=
    (plasma_meas y i).ennreal_ofReal
  rw [occupied,weight,integrable_withDensity_iff_integrable_smul' e
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),box] at j
  rw [occupied,weight,integral_withDensity_eq_integral_toReal_smul e
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),box,integral_prod _ j]
  suffices h : (fun t => ∫ x, (ENNReal.ofReal (plasma y i (t,x))).toReal • g (t,x)
      ∂phaseBox D y i) =ᵐ[volume.restrict (Ioc (0:ℝ) 10)] fun t => ∫ z, g z ∂sample D y i t by
    exact ⟨j.integral_prod_left.congr h,integral_congr_ae h⟩
  filter_upwards with t
  have a : Measurable (Prod.mk t : PairSpace → State) := measurable_const.prodMk measurable_id
  rw [sample,integral_map a.aemeasurable m.aestronglyMeasurable,phaseStock,
    show (fun z => ENNReal.ofReal (density y i 1 t z)) =
      (fun z => ENNReal.ofReal (plasma y i z)) ∘ Prod.mk t from by
        funext z; simp [density,plasma,part] ]
  exact (integral_withDensity_eq_integral_toReal_smul (e.comp a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => g (t,x))).symm

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
