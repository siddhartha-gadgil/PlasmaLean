/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierCut

/-! # The admissible pair family for an annular cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T η Z P L : ℝ} {v ψ : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

theorem localized (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) :
    Localized T η (2*P) L v (cut η Z P ψ G) := by
  have c := Radial.annulus z r (show 0 < 2*η by positivity)
  have l (t) (y) (h : cut η Z P ψ G t y ≠ 0) :
      Radial.ringCut Z P (2*η) y ≠ 0 := fun v => h (by simp [cut,v])
  have b (t) (ht : t ∈ Icc 0 T) (y : Y) :
      ψ t * Radial.ringCut Z P (2*η) y ∈ Icc (0:ℝ) 1 := by
    obtain ⟨e,f⟩ := j.range t ht
    obtain ⟨m,n⟩ := Radial.unit_bound Z P (2*η) y
    exact ⟨mul_nonneg e m,(mul_le_of_le_one_right e n).trans f⟩
  refine ⟨cut_smooth a j p z r,⟨_,c.compact.isCompact,fun t y h => subset_tsupport _ (l t y h)⟩,
    fun _ _ h => cut_low p h,fun t y h => le_of_not_gt fun s => l t y h (c.cap _ s),
    fun t ht y => mul_nonneg (b t ht y).1 (a.nonneg t ht y),?_,?_,fun x => by
      simp [cut,j.stop]⟩
  · intro t ht y
    exact (mul_le_of_le_one_left (a.nonneg t ht y) (b t ht y).2).trans (a.major t ht y)
  intro t ht y i
  rw [cut_rotation a j p z r,cut,abs_mul,abs_of_nonneg (b t ht y).1]
  by_cases s : Radial.ringCut Z P (2*η) y = 0
  · simp [s]
  have ly : 2*η ≤ ‖y.2‖ := le_of_not_gt fun m => s (c.off _ m)
  have uy : ‖y.2‖ ≤ 2*P := le_of_not_gt fun m => s (c.cap _ m)
  have g := mul_le_mul_of_nonneg_left (a.angle t ht y (by linarith) uy i) (b t ht y).1
  simpa only [mul_assoc] using g

def probe (η Z P : ℝ) (ψ : ℝ → ℝ) (G : (ℝ × ℝ) × Space → ℝ) :=
  pair η (cut η Z P ψ G)

theorem admits (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) (q : 0 ≤ L) :
    let W := probe η Z P ψ G
    ∃ S, Absorption.Test T η (2*P) L S W (timePart W) ∧ Absorption.Dominated T η v W :=
  (localized a j p z r).admits p q

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
