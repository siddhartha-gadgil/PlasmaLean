/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartClockProduct

/-! # The observed prefix law is a restriction of a product law -/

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


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

theorem restrict_attached [IsFiniteMeasure μ] (G : Kernel State Run) [IsMarkovKernel G] :
    (μ ⊗ₘ G.comap start start_meas).restrict (Prod.fst ⁻¹' forward) =
      μ.restrict forward ⊗ₘ G.comap start start_meas := by
  apply Measure.ext_prod
  intro A B m j
  have k : (A ×ˢ B) ∩ Prod.fst ⁻¹' forward = (A ∩ forward) ×ˢ B := by
    ext p
    exact and_right_comm
  rw [Measure.restrict_apply (m.prod j),k,Measure.compProd_apply_prod (m.inter forward_meas) j,
    Measure.compProd_apply_prod m j,Measure.restrict_restrict m]

theorem frame_preserving [IsFiniteMeasure F] (r : Arc) (G : Kernel State Run)
    [IsMarkovKernel G] :
    MeasurePreserving (frame r) (((tagged F G).prod clock).restrict admitted)
      (paired r G (arcs F)) := by
  refine ⟨frame_meas r,?_⟩
  rw [frame,← Measure.map_map (filing_meas r) pairAt_meas,admitted,
    ← Measure.restrict_map pairAt_meas (measurable_fst forward_meas),
    exchange_clock,restrict_attached]
  rfl

theorem Complete.frames (q : Complete D y i a J F U r Q) :
    ∃ G : Kernel State Run, IsMarkovKernel G ∧
      MeasurePreserving (frame r) (((tagged F G).prod clock).restrict admitted)
        (readings r Q) := by
  have := q.excursions.sde.finite
  obtain ⟨G,k,l,_⟩ := q.prior
  refine ⟨G,k,?_⟩
  rw [l]
  exact frame_preserving r G
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
