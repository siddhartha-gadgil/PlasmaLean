/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartSample

/-! # Uniformization with true and auxiliary channels -/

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


/-- A compensated representation by one-step laws. The entries equal true
injections plus the endpoints of the auxiliary restarts. The overlap at
an endpoint has zero mass in the instantaneous population. -/
structure Uniformized (D : Set Space) (y : SI.System W) (i : Fin 4) (a : State → ℝ)
    (F : Measure Book) (U : Fin 3 → I → Enlarged → ℝ) : Prop extends Cohort D y i a F U where
  rate : Measurable a
  bounds : ∀ x, a x ∈ Icc 0 3
  split : arcs F = acts F a + acts F (recycle a) + terminal F
  active : ∀ t ∈ I, ((arcs F).restrict (running t)).map (current t ∘ Prod.fst) = sample D y i t
  occupation : (exposure F).map state = occupied D y i 0 10
  events : (acts F a).map state = weight (occupied D y i 0 10) a
  survivors : (terminal F).map state = sample D y i 10
  renew : (arcs F).map start = injected D y i a + (acts F (recycle a)).map state
  contract : (acts F (recycle a)).map start ≤ continuation • (arcs F).map start
  compensate : ∀ r ∈ ({a, recycle a} : Set (State → ℝ)), ∀ {s : ℝ} {E : Set Arc}, Known s E →
    ∀ v : ℝ, acts F r (E ∩ window s v) =
      ∫⁻ x in E, ∫⁻ t in Ico s v, atRisk r x t ∂labTime ∂arcs F
  strict : ∀ r ∈ ({a, recycle a} : Set (State → ℝ)), ∀ᵐ x ∂acts F r,
    (start x).1 ∈ Ioo (0:ℝ) 10 ∧ (start x).1 < x.2 ∧ x.2 < 10 ∧ (state x).1 = x.2

theorem uniformize (d : Regular D) (p : Cohort D y i a F U)
    (m : Measurable a) (b : ∀ x, a x ∈ Icc 0 3) : Uniformized D y i a F U := by
  have := p.sde.finite
  refine ⟨p,m,b,arc_split F m b,fun _ => running_sample p,exposure_map d p,
    acts_map d p m,terminal_sample p,?_,recycle_start p m b,?_,?_⟩
  · rw [arc_entries p,acts_map d p (recycle_meas m)]
    rfl
  · rintro r (rfl|h) s E k v
    · exact compensator F m k v
    · rw [mem_singleton_iff.mp h]
      exact compensator F (recycle_meas m) k v
  · rintro r (rfl|h)
    · exact acts_time p m b
    · rw [mem_singleton_iff.mp h]
      exact acts_time p (recycle_meas m) (recycled_bounds b)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
