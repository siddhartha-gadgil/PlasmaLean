/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMajor

/-! # Laboratory time meshes with a predictable left observation -/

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
variable {j : ℕ}

/-- The j-th label on the uniform mesh of step 1/(n+1), capped at 10. -/
def tick (n j : ℕ) : Stamp := ⟨min ((j:ℚ)/(n+1)) 10,by
  change _ ∈ Icc (0 : ℝ) 10
  push_cast
  exact ⟨by positivity,min_le_right _ _⟩⟩

/-- Left observation in the half-open mesh interval containing t. -/
def preceding (n : ℕ) (t : ℝ) := tick n (⌈t * (n+1)⌉₊ - 1)

/-- Calendar time at every mesh point of the pulse. -/
theorem tick_time (h : j ≤ 10*(n+1)) : instant (tick n j) = (j:ℝ)/(n+1) := by
  have e : (j:ℝ) ≤ 10 * (n+1) := by exact_mod_cast h
  simp only [instant,tick]
  push_cast
  exact min_eq_left ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr e)

@[simp] theorem tick_start (n : ℕ) : instant (tick n 0) = 0 := by
  rw [tick_time (Nat.zero_le _)]
  simp

@[simp] theorem tick_end (n : ℕ) : instant (tick n (10*(n+1))) = 10 := by
  rw [tick_time le_rfl]
  push_cast
  exact mul_div_cancel_right₀ _ (by positivity)

/-- Every step is forward and has the specified length. -/
theorem tick_step (h : j < 10*(n+1)) :
    tick n j ≤ tick n (j+1) ∧ instant (tick n (j+1)) - instant (tick n j) = 1 / (n+1:ℝ) := by
  have e : instant (tick n (j+1)) - instant (tick n j) = 1 / (n+1:ℝ) := by
    rw [tick_time h,tick_time h.le]
    push_cast
    ring
  exact ⟨instant_le.mp (sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ 1 / (n+1:ℝ)))),e⟩

/-- On each half-open mesh interval, the predictable observation is
exactly its left endpoint, including at the right endpoint itself. -/
theorem preceding_eq (h : j < 10*(n+1))
    (k : t ∈ Ioc (instant (tick n j)) (instant (tick n (j+1)))) :
    preceding n t = tick n j := by
  rw [tick_time h.le,tick_time h] at k
  have e : ⌈t * (n+1)⌉₊ = j+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact ⟨(div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.1,
      (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.2⟩
  simp [preceding,e]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
