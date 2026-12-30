/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalPath

/-! # From lifetime costs to the exact Eulerian phase occupation -/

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
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

theorem to_accrued (p : Gross.Tree.Kinetic.Process D y i P) (m : Measurable g)
    (k : Integrable g (occupied D y i 0 10)) :
    ∀ᵐ z ∂P, ENNReal.ofReal (along (gain g) 0 10 z) =
      SurfaceExit.accrued (fun s => ENNReal.ofReal (gain g s)) (Ioc 0 10) z := by
  filter_upwards [(p.integrable g m k).1] with z h
  have c : IntegrableOn (fun t => gain g (travel z t)) (Ioc (0:ℝ) 10 ∩ lived z) :=
    (show IntegrableOn (fun t => gain g (travel z t)) (lived z) volume from
      h.pos_part).mono_set inter_subset_right
  rw [Gross.Tree.Kinetic.along,ofReal_integral_eq_lintegral_ofReal c (ae_of_all _ fun _ => gain_nonneg g _),
    SurfaceExit.accrued,inter_comm (Icc (z first).1 (z last).1)]
  have e : Ioc (0:ℝ) 10 ∩ lived z =ᵐ[volume]
      Ioc (0:ℝ) 10 ∩ Icc (z first).1 (z last).1 := by
    filter_upwards [Ioc_ae_eq_Icc (a:=(z first).1) (b:=(z last).1) (μ:=volume)] with t h
    exact and_congr_right fun _ => h
  rw [Measure.restrict_congr_set e]

theorem expectation (d : Cuts.Regular D) (p : Gross.Tree.Kinetic.Process D y i P)
    (m : Measurable g) (k : Integrable g (occupied D y i 0 10)) :
    (∫ z, along (gain g) 0 10 z ∂P) = ∫ s, gain g s ∂occupied D y i 0 10 := by
  have f : Measurable (fun s => ENNReal.ofReal (gain g s)) := (gain_meas m).ennreal_ofReal
  have c := along_int p (gain_meas m) k.pos_part
  have h : 0 ≤ᵐ[P] along (gain g) 0 10 := ae_of_all _ (fun _ =>
    integral_nonneg fun _ => gain_nonneg _ _)
  rw [integral_eq_lintegral_of_nonneg_ae h c.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gain_nonneg g))
      (gain_meas m).aestronglyMeasurable,lintegral_congr_ae (to_accrued p m k),
    SurfaceExit.occupation p measurableSet_Ioc Ioc_subset_Icc_self f,
    Gross.Tree.Kinetic.Joint.Renewal.full_occupation d y i f]

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
