/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointGross

/-! # The common mark injects exactly the gross alpha-source measure -/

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


variable {A : PhaseMoment.Field Space}

theorem alpha_map (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (e : Daughter (z.u 3) b P w 4 A κ) (D : Set Space) :
    (reactions D y b P w).map (read Local.alpha) = injected D z 3 (conversion b w) := by
  ext T k
  rw [(product_maps g h D k).1,injected,weight,box,phaseBox,
    split D (gross_meas z 3 (conversion_meas g b)).ennreal_ofReal k]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  exact congrArg (fun m : Measure Space => m ((fun v => (t,x,v)) ⁻¹' T))
    (e.alpha_slice (z:=z) t x)

theorem Daughter.alpha_nonneg (g : Operation.Cells P M L w)
    (e : Daughter (z.u 3) b P w 4 A κ) (d : Regular D) :
    ∀ᵐ x ∂box D z 3 0 10, 0 ≤ gross z 3 (conversion b w) x := by
  have := phase_finite d z 3
  have k := gross_meas z 3 (conversion_meas g b)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const k)).mpr
  refine ae_of_all _ fun t => ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
    (k.comp (show Measurable (Prod.mk t : PairSpace → State) from
      measurable_const.prodMk measurable_id)))).mpr
  refine ae_of_all _ fun x => ?_
  have j := g.packed t (Spatial.back x)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
    (e.alpha_gross (z:=z) t x),ae_restrict_of_ae (slots j b)] with v h a d
  rw [indicator_of_mem h] at a
  change 0 ≤ gross z 3 (conversion b w) (t,x,v)
  rw [← a,d.2.2.1]
  exact mul_nonneg (strength_nonneg j b) ENNReal.toReal_nonneg

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
