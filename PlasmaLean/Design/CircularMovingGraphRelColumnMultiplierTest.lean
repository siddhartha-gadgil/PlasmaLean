/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierSmooth

/-! # Building pair probes from a single spacetime weight -/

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

variable {T η P L : ℝ} {S : Set Y} {W : ℝ → Y × Y → ℝ}

theorem assemble (c : ContDiff ℝ ∞ (Function.uncurry W)) (k : IsCompact S)
    (off : ∀ t x, W t x ≠ 0 → x ∈ S ×ˢ S ∧ η ≤ min ‖x.1.2‖ ‖x.2.2‖)
    (a : ∀ t ∈ Icc 0 T, Band η P L (W t)) (z : ∀ x, W T x = 0) :
    Absorption.Test T η P L S W (timePart W) := by
  have v {x : Y × Y} (j : ¬(x ∈ S ×ˢ S ∧ η ≤ min ‖x.1.2‖ ‖x.2.2‖)) (t : ℝ) :
      W t x = 0 ∧ timePart W t x = 0 := by
    have l : ∀ t, W t x = 0 := fun t => by_contra (fun u => j (off t x u))
    exact ⟨l t,by simp [timePart,l]⟩
  refine ⟨k,fun t _ x l => v (fun u => l u.1) t,?_,a,z,fun t _ => slices c t,
    times c,c.continuous,?_,(joint_gradient c).continuous,(joint_angular c).continuous⟩
  · intro t _ x h
    by_contra g
    exact h.elim (fun j => j (v (fun u => g u.2) t).1)
      (fun j => j (v (fun u => g u.2) t).2)
  have l := (c.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y:=((1,0):ℝ × Y × Y)))
  convert l using 1
  funext x
  exact partial_apply c x.2 x.1

def pair (η : ℝ) (F : ℝ → Y → ℝ) (t : ℝ) (x : Y × Y) :=
  rectangle η η (x.2-x.1) * F t x.1

variable {F : ℝ → Y → ℝ}

theorem pair_smooth (η : ℝ) (c : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (pair η F)) :=
  ((rectangle_smooth η η).comp
    ((contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd))).mul
      (c.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))

theorem pair_rotation (η : ℝ) (c : ContDiff ℝ ∞ (Function.uncurry F)) (t : ℝ)
    (i : Fin 3) (x : Y × Y) :
    pairedRotation i (pair η F t) x = rectangle η η (x.2-x.1) * rotation i (F t) x.1 := by
  have j : ContDiff ℝ ∞ (F t) := c.comp (contDiff_const.prodMk contDiff_id)
  rw [show pair η F t = (fun y => rectangle η η (y.2-y.1) * F t y.1) from rfl]
  erw [(rectangle_fixed η η).pass (j.comp contDiff_fst) i]
  exact congrArg (_ * ·) (paired_fst i (j.differentiable (by simp)) x)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
