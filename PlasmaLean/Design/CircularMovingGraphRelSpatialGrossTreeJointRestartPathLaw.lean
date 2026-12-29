/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPathRisk

/-! # Conditional conversion law on complete finite histories -/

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

theorem finish_reading (v : ℝ)
    (o : MeasurableSet E) (e : reads r s T E) (q : ∀ᵐ h ∂Q, Coherent h) :
    Q.map (atEnd r) (E ∩ visitWindow s v) = Q (T ∩ finish ⁻¹' Ico s v) := by
  rw [Measure.map_apply (end_meas r) (o.inter (visitWindow_meas s v))]
  apply measure_congr
  filter_upwards [q] with h c
  change (atEnd r h ∈ E ∧ (atEnd r h).2.2 ∈ Ico s v) ↔
    h ∈ T ∧ finish h ∈ Ico s v
  rw [c.last_stamp]
  by_cases j : finish h ∈ Ico s v
  · have k := c.nonempty
    have l : s ≤ (Join.entry h (Join.length h - 1)).2 := j.1.trans_eq (c.last_stamp r).symm
    exact and_congr (e h c _ (by omega) l).symm Iff.rfl
  simp [j]

/-- A terminal atom at the observation time is never counted as a
conversion. The test set may depend on the observed prefix of the full
trajectory. Rates are summed only on the actual visited intervals. -/
theorem Chain.path_compensator [IsMarkovKernel K] (c : Chain F a J r K Q)
    (p : Uniformized D y i a F U) (e : MeasurableSet[clockHistory r s] T) (h : v ≤ 10) :
    Join.done state K Q (T ∩ finish ⁻¹' Ico s v) =
      ∫⁻ x in T, pathRisk a s v x ∂Join.done state K Q := by
  obtain ⟨m,E,j,l⟩ := e
  rw [← finish_reading v j.meas l (c.coherent p),c.visit_compensator p j h]
  exact risk_on_readings p.rate v j.meas m l (c.coherent p)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
