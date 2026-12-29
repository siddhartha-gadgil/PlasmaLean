/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartHistory

/-! # Reading accumulated exposure without revealing a future ring -/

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

def savedRisk (a : State → ℝ) (s v : ℝ) (x : Visit) :=
  ∑' m, if m ≤ x.1.2.1 then risk a s v (saved m x) else 0

theorem savedRisk_meas (m : Measurable a) (s v : ℝ) :
    Measurable (savedRisk a s v) :=
  Measurable.tsum fun n => Measurable.ite
    (measurableSet_le measurable_const measurable_fst.snd.fst)
    ((risk_meas m s v).comp (saved_meas n)) measurable_const

theorem risk_censored (a : State → ℝ) (s : ℝ) (z : Enlarged)
    (i : v ≤ t) (j : v ≤ u₀) :
    risk a s v (z,t) = risk a s v (z,u₀) := by
  apply setLIntegral_congr_fun measurableSet_Ico
  intro u k
  simp [atRisk,running,(k.2.trans_le i).le,(k.2.trans_le j).le]

theorem savedRisk_censored (a : State → ℝ) (s : ℝ) (b : Archive) (z : Enlarged)
    (i : v ≤ t) (j : v ≤ u₀) :
    savedRisk a s v (b,z,t) = savedRisk a s v (b,z,u₀) := by
  apply tsum_congr
  intro n
  by_cases l : n < b.2.1
  · simp [saved,l]
  simp [saved,l,risk_censored a s z i j]

theorem Coherent.accumulated (c : Coherent h₀) (a : State → ℝ) (s : ℝ) (r : Arc)
    (l : n < Join.length h₀) (i : v ≤ (Join.entry h₀ n).2) :
    pathRisk a s v h₀ = savedRisk a s v (atVisit r n h₀) := by
  apply tsum_congr
  intro m
  change partRisk a s v m h₀ =
    if m ≤ n then risk a s v (saved m (atVisit r n h₀)) else 0
  by_cases j : m ≤ n
  · rw [ite_eq_left j,saved_eq r h₀ j,partRisk,
      indicator_of_mem (show h₀ ∈ Join.available State Arc m from j.trans_lt l)]
  rw [ite_eq_right j,partRisk]
  by_cases k : m < Join.length h₀
  · rw [indicator_of_mem (show h₀ ∈ Join.available State Arc m from k)]
    have b : v ≤ (start (Join.entry h₀ m)).1 := by
      rw [c.left k]
      rw [c.right l] at i
      exact i.trans (c.mono (lt_of_not_ge j) k.le)
    rw [risk]
    refine (setLIntegral_congr_fun measurableSet_Ico (g:=fun _ => 0) ?_).trans lintegral_zero
    intro w f
    have d : Join.entry h₀ m ∉ running w := fun d => f.2.not_ge (b.trans d.1)
    simp [atRisk,d]
  exact indicator_of_notMem (show h₀ ∉ Join.available State Arc m from k) _
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
