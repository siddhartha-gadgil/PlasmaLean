/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartLifetime

/-! # Loss of restart mass and uniform chance of surviving to the pulse end -/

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


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


theorem terminal_parent (p : Cohort D y i a F U) :
    (terminal F).map Prod.fst = survival 10 • enlargedLaw F := by
  have := p.sde.finite
  let g := fun z : Enlarged => (z, (10:ℝ))
  have j : Measurable g := measurable_id.prodMk measurable_const
  have m : ∀ᵐ z ∂enlargedLaw F, z ∈ g ⁻¹' forward := p.starts.mono fun _ h => h.2.le
  rw [terminal,Measure.prod_smul_right,Measure.prod_dirac,Measure.restrict_smul,
    Measure.restrict_map j forward_meas,Measure.restrict_eq_self_of_ae_mem m,
    Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_map measurable_fst j]
  exact congrArg (fun μ : Measure Enlarged => survival 10 • μ) Measure.map_id

def continuation := 1 - survival 10

theorem continuation_lt_one : continuation < 1 :=
  ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (survival_pos _).ne'

theorem recycle_parent (p : Cohort D y i a F U) (m : Measurable a) (b : ∀ x, a x ∈ Icc 0 3) :
    (acts F (recycle a)).map Prod.fst ≤ continuation • paths F := by
  have := p.sde.finite
  have := p.finite
  have h := arcs_parent p
  rw [arc_split F m b,Measure.map_add _ _ measurable_fst,Measure.map_add _ _ measurable_fst,
    terminal_parent p] at h
  refine Measure.le_iff.mpr fun B _ => ?_
  rw [smul_apply,smul_eq_mul]
  apply ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top
    (show survival 10 ≠ ⊤ from ENNReal.ofReal_ne_top) (measure_ne_top (paths F) B))
  rw [← add_mul,continuation,tsub_add_cancel_of_le (survival_le (by norm_num : (0:ℝ) ≤ 10)),one_mul]
  have k := congrArg (fun μ : Measure Enlarged => μ B) h
  rw [add_apply,add_apply,smul_apply,smul_eq_mul] at k
  exact le_trans (add_le_add le_add_self (mul_le_mul_right (paths_le p.starts B) _)) k.le

theorem recycle_start (p : Cohort D y i a F U) (m : Measurable a) (b : ∀ x, a x ∈ Icc 0 3) :
    (acts F (recycle a)).map start ≤ continuation • (arcs F).map start := by
  change (acts F _).map (initialPhase ∘ Prod.fst) ≤ _ • (arcs F).map (initialPhase ∘ Prod.fst)
  rw [← Measure.map_map initialPhase_meas measurable_fst,
    ← Measure.map_map initialPhase_meas measurable_fst,arcs_parent p,
    ← Measure.map_smul _ initialPhase_meas.aemeasurable]
  exact Measure.map_mono (recycle_parent p m b) initialPhase_meas
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
