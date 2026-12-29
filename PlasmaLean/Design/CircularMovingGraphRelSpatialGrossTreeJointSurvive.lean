/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutronBorn

/-! # The measured neutron population has no preterminal sink -/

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

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


variable {M L : ℝ} {D : Set Space} {y z : SI.System W} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}


theorem neutron_nonneg (g : Operation.Cells P M L w)
    (e : Daughter u b P w 5 0 κ) (t : ℝ) (x : Space) :
    ∀ᵐ v ∂PhaseMoment.cap u.R, 0 ≤ u.S t x v := by
  have l := g.packed t (Spatial.back x)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (slots l b),
    ae_restrict_of_ae (e.source t x)] with v k i j
  have a := i.2.2.2
  rw [j,indicator_of_mem k] at a
  rw [a]
  exact mul_nonneg (strength_nonneg l b) ENNReal.toReal_nonneg

theorem no_neutron_sink (g : Operation.Cells P M L w)
    (e : Daughter u b P w 5 0 κ) (n : NeutronObserver z u κ) (D : Set Space) :
    removed D z 3 = 0 := by
  have s (t : ℝ) (x : Space) : sinkSlice z 3 t x = 0 := by
    unfold sinkSlice
    rw [n.radius,n.source,← withDensity_zero (μ:=PhaseMoment.cap (ratio*u.R))]
    apply withDensity_congr_ae
    filter_upwards [cap_inverse ratio_pos (neutron_nonneg g e t x)] with v h
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg ratio_pos.le _)) h))
  ext T k
  rw [removed_apply D z 3 k]
  simp [s]

/-- Survival to the end of the measured pulse. -/
theorem survives (p : WeakSDE D y i F U) (j : removed D y i = 0) :
    ∀ᵐ w ∂enlargedLaw F, (exitState w.1).1 = 10 := by
  have e : ∀ᵐ w ∂F, (exitState w).1 = 10 := by
    apply ae_of_ae_map (f:=exitState) exit_meas.aemeasurable (p:=fun z => z.1 = 10)
    have a : F.map exitState = sample D y i 10 + removed D y i := p.removals
    rw [a,j,add_zero]
    exact clock_stamp _
  rw [← p.projection] at e
  exact ae_of_ae_map measurable_fst.aemeasurable e

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
