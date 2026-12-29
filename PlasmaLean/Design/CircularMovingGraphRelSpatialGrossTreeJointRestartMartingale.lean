/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartAccounting

/-! # The compensated physical conversion count is a martingale -/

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

theorem Complete.centered (q : Complete D y i a J F U r Q)
    {j k : I} (l : j ≤ k) (e : MeasurableSet[pulseHistory r j] T) :
    (∫ h in T, compensated a j h ∂Q) = ∫ h in T, compensated a k h ∂Q := by
  have := q.joined.finite
  have b (z : I) : (∫ h in T, compensated a z h ∂Q) =
      (∫ h in T, countBefore z h ∂Q) - ∫ h in T, accumulated a z h ∂Q :=
    integral_sub (count_integrable z).integrableOn (q.risk_integrable z).integrableOn
  rw [b j,b k,count_add l T,q.risk_add l e,add_sub_add_right_eq_sub]

theorem Complete.martingale (q : Complete D y i a J F U r Q) :
    Martingale (compensated a) (pulseHistory r) Q := by
  have := q.joined.finite
  have m := adapted_compensated q.excursions.rate r
  have k (j : I) : Integrable (compensated a j) Q :=
    (count_integrable j).sub (q.risk_integrable j)
  refine ⟨m,?_⟩
  intro i j l
  exact (ae_eq_condExp_of_forall_setIntegral_eq ((pulseHistory r).le i) (k j)
    (fun _ _ _ => (k i).integrableOn) (fun _ e _ => q.centered l e)
    (m i).aestronglyMeasurable).symm
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
