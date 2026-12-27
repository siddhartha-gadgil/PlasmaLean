/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetChain
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalGradient

/-! # Classical error of the three-dimensional planar comparison -/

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

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

open Wedge.Remove

theorem rotate_norm (L : Space →L[ℝ] ℝ) :
    ‖L.comp c.O.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa using L.le_opNorm (c.O x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa using (L.comp c.O.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (c.O.symm x)

def part (U : ℝ → Y → ℝ) (x : ℝ × Y) :=
  fderiv ℝ (fun p => U x.1 (x.2.1,p)) x.2.2

theorem lifted_slice (U : ℝ → Y → ℝ) (z : Domain)
    (d : ContDiff ℝ ∞ (U z.1)) :
    fderiv ℝ (sliceP (c.lift U) z) z.2.2 =
      (part U (c.project z)).comp c.O.toContinuousLinearEquiv.toContinuousLinearMap := by
  have h : ContDiff ℝ ∞ (fun p => U z.1 (c.axial z.2.1,p)) :=
    d.comp (contDiff_const.prodMk contDiff_id)
  exact (((h.differentiable (by simp)) _).hasFDerivAt.comp z.2.2
    c.O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv

theorem gradient_difference {U V : ℝ → Y → ℝ}
    (d : ContDiff ℝ ∞ (Function.uncurry U)) (z : Domain)
    (v : ContDiff ℝ ∞ (V z.1)) :
    ‖grad (c.lift U) z - fderiv ℝ (sliceP (c.lift V) z) z.2.2‖ =
      ‖part U (c.project z) - part V (c.project z)‖ := by
  have u : ContDiff ℝ ∞ (U z.1) := d.comp (contDiff_const.prodMk contDiff_id)
  rw [grad_slice ((c.smooth d).differentiable (by simp) _),
    c.lifted_slice U z u,c.lifted_slice V z v,← c.rotate_norm
      (part U (c.project z) - part V (c.project z))]
  rfl

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

def driver (i : Fin 6) := Wedge.Remove.field (masses i) (charges e i)
  (c.vector (signalE r)) (c.vector (signalB r))

def kinetic (i : Fin 6) (α : ℝ) (f : Domain → ℝ) (z : Domain) :=
  fderiv ℝ f z (1,c.driver r i z) -
    α / ‖z.2.2‖^3 * AngleTest.lap (sliceP f z) z.2.2

def emission (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (z : Domain) :=
  Change.slice (Q i) z.1 (c.reduced z.2)

theorem error (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α : ℝ)
    {a b θ : ℝ} (pa : 0 < a) (pb : 0 < b) (pt : 0 < θ) (z : Domain) :
    c.kinetic r i α (c.lift (Causal.profile r i a b θ)) z - c.emission Q i z =
      Causal.residual r Q i α a b θ (c.project z) := by
  have d := Causal.profile_smooth r i pa pb pt
  rw [kinetic,driver,c.stream d,c.lap d]
  simp only [Causal.residual,emission,speciesFlow,project,reduced,c.O.norm_map]

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
