/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoStopped

/-! # The stochastic sums are finite combinations of stopped gains -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}
variable {M : I → Book → ℝ} {s₀ t₀ : I}

def meshTime (n k : ℕ) : I := ⟨instant (tick n k),(tick n k).property⟩

def rollingStep (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ) (n k : ℕ) :=
  ∑ l, stoppedGain (noise y i l) (coefficient G (meshTime n k) l)
    (meshTime n k) (meshTime n (k+1))

theorem rolling_eq (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ)
    (n k : ℕ) (h : k < 10*(n+1)) (v : I) :
    rollingStep y i G n k v = itoStep y i G (clipTick v n k) (clipTick v n (k+1)) := by
  have d : meshTime n k ≤ meshTime n (k+1) := instant_le.mpr (tick_step h).1
  ext z
  simp only [rollingStep,stoppedGain,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,itoStep,
    coefficient]
  change _ = ∑ l, G l (travel z (min v (meshTime n k)).val) *
    (noise y i l (min v (meshTime n (k+1))) z - noise y i l (min v (meshTime n k)) z)
  rcases le_total (meshTime n k) v with e|e
  · rw [min_eq_right e]
  simp [min_eq_left e,min_eq_left (e.trans d)]

theorem ito_rolling (y : SI.System W) (i : Fin 4) (G : Fin 3 → State → ℝ) (n : ℕ) :
    itoSum y i G n = ∑ k ∈ Finset.range (10*(n+1)), rollingStep y i G n k := by
  funext v
  rw [itoSum,itoPartial,Finset.sum_apply]
  exact Finset.sum_congr rfl fun k h => (rolling_eq y i G n k (Finset.mem_range.mp h) v).symm

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
