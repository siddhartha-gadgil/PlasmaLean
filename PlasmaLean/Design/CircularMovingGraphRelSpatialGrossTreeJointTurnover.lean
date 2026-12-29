/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointFlux

/-! # Disintegrate conversions over the measured physical location and time -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


theorem slowed_density (g : Operation.Cells P M L w) (D : Set Space) (z : SI.System W)
    (b : Calibrated) :
    slowed D z b w = weight (box D z 3 0 10) (exitsDensity z b w) := by
  unfold slowed occupied weight
  rw [← withDensity_mul _ (plasma_meas z 3).ennreal_ofReal
    (conversion_meas g b).ennreal_ofReal]
  congr 1
  funext t
  exact (ENNReal.ofReal_mul' (conversion_bounds g b t).1).symm

theorem turnover_eq (g : Operation.Cells P M L w) (e : Daughter (z.u 3) b P w 4 A κ)
    (t : ℝ) (x : Space) :
    (∫⁻ v, ENNReal.ofReal (exitsDensity z b w (t,x,v)) ∂PhaseMoment.cap (z.u 3).R) =
      ENNReal.ofReal (turnover b (w t (Spatial.back x))) := by
  have h := exits_bounds g z b t x
  have k : Measurable (fun v => exitsDensity z b w (t,x,v)) :=
    (exits_density_meas g z b).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have j : Integrable (fun v => exitsDensity z b w (t,x,v)) (PhaseMoment.cap (z.u 3).R) := by
    apply (integrable_const ((z.u 3).M * 3)).mono' k.aestronglyMeasurable
    filter_upwards [h] with v m
    rw [Real.norm_of_nonneg m.1]
    exact m.2
  rw [← ofReal_integral_eq_lintegral_ofReal j (h.mono fun _ s => s.1),exits_local e]

def site (z : State) := (z.1,z.2.1)

theorem site_meas : Measurable site := measurable_fst.prodMk measurable_snd.fst

theorem site_formula (g : Operation.Cells P M L w) (e : Daughter (z.u 3) b P w 4 A κ)
    (D : Set Space) {f : ℝ × Space → ℝ≥0∞} (m : Measurable f) :
    (∫⁻ y, f (site y) ∂slowed D z b w) =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D,
        ENNReal.ofReal (turnover b (w t (Spatial.back x))) * f (t,x) := by
  have k := (exits_density_meas g z b).ennreal_ofReal
  have j : Measurable (fun y => f (site y)) := m.comp site_meas
  rw [slowed_density g,weight,lintegral_withDensity_eq_lintegral_mul _ k j,box,phaseBox,
    lintegral_prod _ (k.mul j).aemeasurable]
  apply lintegral_congr
  intro t
  have n := (k.mul j).comp (show Measurable (Prod.mk t : PairSpace → State)
    from measurable_const.prodMk measurable_id)
  erw [lintegral_prod _ n.aemeasurable]
  apply lintegral_congr
  intro x
  have l : Measurable (fun v => ENNReal.ofReal (exitsDensity z b w (t,x,v))) :=
    k.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫⁻ v, ENNReal.ofReal (exitsDensity z b w (t,x,v)) * f (t,x)
    ∂PhaseMoment.cap (z.u 3).R) = _
  rw [lintegral_mul_const _ l,turnover_eq g e]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
