/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDiscount

/-! # The discounted new entries consist of true births and restart flux -/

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


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


def restarts (D : Set Space) (z : SI.System W) (i : Fin 4) (a : State → ℝ) :=
  weight (occupied D z i 0 10) (recycle a)

theorem restart_flux (d : Regular D) (m : Measurable a) (c : ∀ z, a z ≤ 3)
    (p : ∀ᵐ z ∂box D y i 0 10, 0 ≤ gross y i a z) :
    weight (created D (system y) i) discount = injected D y i a + restarts D y i a := by
  rw [created,discount_weight (signed_meas _ _)]
  unfold injected restarts occupied weight
  rw [← withDensity_mul _ (plasma_meas y i).ennreal_ofReal
    (recycle_meas m).ennreal_ofReal,
    ← withDensity_add_left (gross_meas y i m).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [p,plasma_nonneg d y i 0 10] with z h k
  change ENNReal.ofReal (signed (system y) i z * discount z) =
    ENNReal.ofReal (gross y i a z) +
    ENNReal.ofReal (plasma y i z) * ENNReal.ofReal (recycle a z)
  rw [recycle,← ENNReal.ofReal_mul k,← ENNReal.ofReal_add h (mul_nonneg k (sub_nonneg.mpr (c z))),
    signed_scaled,discount,mul_comm,← mul_assoc,inv_mul_cancel₀ (factor_pos _).ne',one_mul]
  unfold gross
  ring_nf

theorem clock_flux (m : Measurable a) (c : ∀ z, a z ∈ Icc 0 3)
    (D : Set Space) (z : SI.System W) (i : Fin 4) :
    weight (occupied D z i 0 10) (fun _ => 3) =
      weight (occupied D z i 0 10) a + restarts D z i a := by
  unfold restarts weight
  rw [← withDensity_add_left m.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal 3 = ENNReal.ofReal (a x) + ENNReal.ofReal (3 - a x)
  rw [← ENNReal.ofReal_add (c x).1 (sub_nonneg.mpr (c x).2),add_sub_cancel]

def paths (F : Measure Book) :=
  (enlargedLaw F).withDensity (fun z => ENNReal.ofReal (discount (initialPhase z)))

theorem paths_entry (p : WeakSDE D (system y) i F U)
    (u : ∀ᵐ x, (y.u i).number 0 x = 0) :
    (paths F).map initialPhase = weight (created D (system y) i) discount := by
  have v : ∀ᵐ x, ((system y).u i).number 0 x = 0 :=
    u.mono fun x h => (empty_initial y x).trans h
  have a : (enlargedLaw F).map initialPhase = _ := absent_entry p v
  rw [← a,weight]
  exact weighted_map _ initialPhase_meas discount_meas.ennreal_ofReal

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
