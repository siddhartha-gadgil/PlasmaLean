/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRedraw

/-! # Energy and momentum of the calibrated ash redraw -/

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


/-- A conversion samples a fast alpha in the actual active energy band. -/
theorem conversion_band (g : Operation.Cells P M L w) (D : Set Space)
    (z : SI.System W) (b : Calibrated) :
    ∀ᵐ x ∂slowed D z b w, shellK Collision.A x.2.2 ∈ Ioo 1000 7000 := by
  apply (ae_withDensity_iff (conversion_meas g b).ennreal_ofReal).mpr
  filter_upwards with x h
  by_contra k
  exact h (by simp [conversion,Window.alphaGate_off x.2.2 k])

/-- The distribution of the rethermalized momentum is isotropic. -/
theorem ash_symmetric (b : Calibrated) : b.ash.law.map Neg.neg = b.ash.law := by
  have e := weighted_map (volume : Measure Space) (g:=Neg.neg) measurable_neg
    b.ash.window.smooth.continuous.measurable.ennreal_ofReal
  rw [Measure.map_neg_eq_self (volume : Measure Space)] at e
  have f : ((fun v => ENNReal.ofReal (b.ash.density v)) ∘ Neg.neg) =
      fun v => ENNReal.ofReal (b.ash.density v) :=
    funext fun v => congrArg ENNReal.ofReal (b.ash.window.radial _ _ (norm_neg v))
  rw [f] at e
  exact e

theorem ash_centered (b : Calibrated) : (∫ v, v ∂b.ash.law) = 0 := by
  have e := integral_map (μ:=b.ash.law) (φ:=Neg.neg) measurable_neg.aemeasurable
    (f:=id) measurable_id.aestronglyMeasurable
  rw [ash_symmetric] at e
  change (∫ v, v ∂b.ash.law) = ∫ v, -(id v) ∂b.ash.law at e
  rw [integral_neg id] at e
  have j : (2:ℝ) • (∫ v, v ∂b.ash.law) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp j).resolve_left (by norm_num)

theorem ash_integrable (b : Calibrated) :
    Integrable (shellK Collision.A) b.ash.law ∧ Integrable id b.ash.law := by
  have h : 0 < Collision.A := masses_pos 3
  constructor
  · apply (integrable_const (100:ℝ)).mono'
      (shellK_smooth h).continuous.aestronglyMeasurable
    filter_upwards [b.ash.support] with v k
    exact (Real.norm_of_nonneg k.1).le.trans k.2
  apply (integrable_const (100 + Collision.A)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [b.ash.support] with v k
  have l : ‖v‖ ≤ √(Collision.A^2 + ‖v‖^2) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  exact l.trans (sub_le_iff_le_add.mp k.2)

/-- The outgoing kinetic energy 22.5 keV is the mean of the
sampled momentum distribution. -/
theorem ash_mean (b : Calibrated) : (∫ v, shellK Collision.A v ∂b.ash.law) = 22.5 :=
  (b.ash.mean_eq id).symm.trans b.slow

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
