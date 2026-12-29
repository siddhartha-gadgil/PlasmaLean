/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxThin

/-! # Simultaneous interval approximation with two translated bumps -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}


structure Step (h e : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  range : ∀ x, g x ∈ Icc (0:ℝ) 1
  flat : ∀ x, |x| ≤ h → g x = 1
  stop : ∀ x, h+e ≤ |x| → g x = 0

theorem step (p : 0 < h) (u : 0 < e) : ∃ g, Step h e g := by
  let f : ContDiffBump (0:ℝ) := ⟨h,h+e,p,lt_add_of_pos_right _ u⟩
  refine ⟨f,f.contDiff,fun _ => ⟨f.nonneg,f.le_one⟩,?_,?_⟩
  · intro x hx
    exact f.one_of_mem_closedBall (by rw [mem_closedBall,Real.dist_eq,sub_zero]; exact hx)
  · intro x hx
    exact f.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hx)

def gate (g : ℝ → ℝ) (h a b s : ℝ) := g (s-(a+h)) * g (s-(b-h))

theorem Step.range_gate (w : Step h e g) (a b s : ℝ) :
    gate g h a b s ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (w.range _).1 (w.range _).1,
    (mul_le_of_le_one_right (w.range _).1 (w.range _).2).trans (w.range _).2⟩

theorem Step.vanish (w : Step h e g) (x : t ≤ a-e ∨ b+e ≤ t) :
    gate g h a b t = 0 := by
  rcases x with l|l
  · unfold gate
    rw [w.stop (t-(a+h)) (by linarith [neg_le_abs (t-(a+h))]),zero_mul]
  unfold gate
  rw [w.stop (t-(b-h)) (by linarith [le_abs_self (t-(b-h))]),mul_zero]

theorem Step.matching (w : Step h e g) (p : 0 < e) (l : |a| ≤ h) (r : |b| ≤ h)
    (u : ¬ |t-a| ≤ e) (v : ¬ |t-b| ≤ e) :
    gate g h a b t = (Ioo a b).indicator (fun _ => (1:ℝ)) t := by
  by_cases i : t ∈ Ioo a b
  · have m := abs_le.mp l
    have n := abs_le.mp r
    obtain ⟨t₁,t₂⟩ := i
    rw [indicator_of_mem (show t ∈ Ioo a b from ⟨t₁,t₂⟩)]
    unfold gate
    rw [w.flat (t-(a+h)) (abs_le.mpr (by constructor <;> linarith)),
      w.flat (t-(b-h)) (abs_le.mpr (by constructor <;> linarith)),one_mul]
  rw [indicator_of_notMem i]
  apply w.vanish
  by_contra! m
  apply i
  constructor
  · by_contra! q
    exact u (abs_le.mpr (by constructor <;> linarith))
  · by_contra! q
    exact v (abs_le.mpr (by constructor <;> linarith))

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
