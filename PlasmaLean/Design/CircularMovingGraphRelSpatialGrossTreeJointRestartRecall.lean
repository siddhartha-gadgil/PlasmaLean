/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalHistory

/-! # Recovering the full phase from observations strictly before the cutoff -/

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

variable {g : State → ℝ} {H : Measure Run}

theorem preceding_strict (n : ℕ) (v : 0 < t) : instant (preceding n t) < t := by
  let j := ⌈t * (n+1)⌉₊
  have k : j ≠ 0 := (Nat.ceil_pos.mpr (show 0 < t * (n+1) by positivity)).ne'
  have b : (↑(j-1) : ℝ) < t * (n+1) :=
    ((Nat.ceil_eq_iff k).mp (show ⌈t * (n+1)⌉₊ = j from rfl)).1
  change instant (tick n (j-1)) < t
  simp only [instant,tick]
  push_cast
  exact (min_le_left _ _).trans_lt ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr b)

/-- Retain only rational phase values strictly before the observation.
The launch point fills unused slots. -/
def prefixBook (j : I) (h : Run) : Book :=
  fun x => if instant x < j.val then phase h (instant x) else Join.origin h

theorem prefixBook_meas (r : Arc) (j : I) :
    Measurable[kineticHistory r j] (prefixBook j) := by
  let : MeasurableSpace Run := kineticHistory r j
  apply Measurable.of_eval
  intro x
  by_cases m : instant x < j.val
  · simpa only [prefixBook,ite_eq_left m] using
      kinetic_phase r (b₀:=⟨instant x,x.property⟩) (j₀:=j) m
  simpa only [prefixBook,ite_eq_right m] using kinetic_initial r j

theorem Dynamics.recall (d : Dynamics D y i h₀) (p : t ∈ Icc (0:ℝ) j.val) :
    travel (prefixBook j h₀) t = phase h₀ t := by
  have z : t ∈ I := ⟨p.1,p.2.trans j.property.2⟩
  have m := d.full_continuous.continuousAt.tendsto.comp (approach_time z)
  have k (n : ℕ) : readout (2^n) (prefixBook j h₀,t) = phase h₀ (instant (approach t n)) := by
    unfold readout prefixBook approach
    dsimp only
    split
    · rfl
    next b =>
      have v : t ≤ 0 := le_of_not_gt fun e => b ((preceding_strict (2^n) e).trans_le p.2)
      exact (d.phase_before ((preceding_le (2^n) p.1).trans (v.trans d.interval.1.le))).symm
  unfold travel recovered
  simp_rw [k]
  exact m.limUnder_eq

theorem Complete.phase_known (q : Complete D y i a J F U r Q) (j : I) :
    Measurable[physicalHistory r Q j] (atTime j.val) := by
  refine history_version (g:=fun h => travel (prefixBook j h) j.val) (atTime_meas _) ?_ ?_
  · exact recovered_meas.comp ((prefixBook_meas r j).prodMk measurable_const)
  exact q.dynamics.mono fun _ d => (d.recall (j:=j) ⟨j.property.1,le_rfl⟩).symm
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
