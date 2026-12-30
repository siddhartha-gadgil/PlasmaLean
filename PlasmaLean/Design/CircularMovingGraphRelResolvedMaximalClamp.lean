/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalScalar

/-! # Differentiating a scalar transition frozen at its endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

namespace Window
variable {f g' : ℝ → ℝ} {x s : ℝ}

theorem left (h : ∀ x, HasDerivAt f (g' x) x) (e : g' 0 = 0) (x : ℝ) :
    HasDerivAt (fun t => f (max t 0)) (g' (max x 0)) x := by
  rcases lt_trichotomy x 0 with v|rfl|v
  · rw [max_eq_right v.le,e]
    exact (hasDerivAt_const x (f 0)).congr_of_eventuallyEq <|
      (gt_mem_nhds v : ∀ᶠ t in 𝓝 x, t < 0).mono fun _ i => by simp only [max_eq_right i.le]
  · rw [max_self,e]
    have a : HasDerivWithinAt (fun t => f (max t 0)) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (f 0)).hasDerivWithinAt.congr
      · exact fun _ j => by rw [max_eq_right (mem_Iic.mp j)]
      simp
    have b : HasDerivWithinAt (fun t => f (max t 0)) 0 (Ici 0) 0 := by
      have q := h 0
      rw [e] at q
      apply q.hasDerivWithinAt.congr
      · exact fun _ j => by rw [max_eq_left (mem_Ici.mp j)]
      simp
    exact (a.union b).hasDerivAt (by simp)
  rw [max_eq_left v.le]
  exact (h x).congr_of_eventuallyEq <|
    (lt_mem_nhds v : ∀ᶠ t in 𝓝 x, 0 < t).mono fun _ i => by simp only [max_eq_left i.le]

theorem right (h : ∀ x, HasDerivAt f (g' x) x) (e : g' 1 = 0) (x : ℝ) :
    HasDerivAt (fun t => f (min t 1)) (g' (min x 1)) x := by
  rcases lt_trichotomy x 1 with v|rfl|v
  · rw [min_eq_left v.le]
    exact (h x).congr_of_eventuallyEq <|
      (gt_mem_nhds v : ∀ᶠ t in 𝓝 x, t < 1).mono fun _ i => by simp only [min_eq_left i.le]
  · rw [min_self,e]
    have a : HasDerivWithinAt (fun t => f (min t 1)) 0 (Ici 1) 1 := by
      apply (hasDerivAt_const (1:ℝ) (f 1)).hasDerivWithinAt.congr
      · exact fun _ j => by rw [min_eq_right (mem_Ici.mp j)]
      simp
    have b : HasDerivWithinAt (fun t => f (min t 1)) 0 (Iic 1) 1 := by
      have q := h 1
      rw [e] at q
      apply q.hasDerivWithinAt.congr
      · exact fun _ j => by rw [min_eq_left (mem_Iic.mp j)]
      simp
    exact (a.union b).hasDerivAt (by simp)
  rw [min_eq_right v.le,e]
  exact (hasDerivAt_const x (f 1)).congr_of_eventuallyEq <|
    (lt_mem_nhds v : ∀ᶠ t in 𝓝 x, 1 < t).mono fun _ i => by simp only [min_eq_right i.le]

end Window
end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
