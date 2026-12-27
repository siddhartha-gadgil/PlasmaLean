/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionTrace
public import PlasmaLean.Design.CircularMovingGraphRelColumnSquareParts

/-! # Angular diffusion and the rotation error of a smoothed density -/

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

variable {F k : Y → ℝ} {N : Space → ℝ} {a b : ℝ}

def spinError (F k : Y → ℝ) (N : Space → ℝ) (j : Fin 3) (x : Y) :=
  rotation j (sweep (weightedPhase N F) k) x - N x.2 * rotation j (sweep F k) x

theorem spin_smooth (m : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (h : Line.Bounded N) (d : ContDiff ℝ ∞ N)
    (j : Fin 3) : ContDiff ℝ ∞ (spinError F k N j) :=
  (rotation_smooth (sweep_smooth (weighted_local h m) c s) j).sub
    ((d.comp contDiff_snd).mul (rotation_smooth (sweep_smooth m c s) j))

theorem spin_deriv {A B W : Y → ℝ} (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B)
    (v : ContDiff ℝ ∞ W) (r : SpinFree W) (j : Fin 3) (x : Y) :
    rotation j (fun y => A y - W y * B y) x =
      rotation j A x - W x * rotation j B x := by
  have z := r.zero (v.of_le (by simp)) j x
  have l := (v.differentiable (by simp) x)
  have m := (b.differentiable (by simp) x)
  unfold rotation at *
  erw [fderiv_sub (a.differentiable (by simp) x) (l.mul m),fderiv_mul l m]
  simp [z]

theorem spin_split (m : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (h : Line.Bounded N) (d : ContDiff ℝ ∞ N)
    (v : ∀ p q, ‖p‖ = ‖q‖ → N p = N q) (x : Y) :
    angular (sweep (weightedPhase N F) k) x = N x.2 * angular (sweep F k) x +
      ∑ j, rotation j (spinError F k N j) x := by
  have r : SpinFree (fun z => N z.2) := fun _ => v
  rw [angular,angular,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold spinError
  erw [spin_deriv (rotation_smooth (sweep_smooth (weighted_local h m) c s) j)
      (rotation_smooth (sweep_smooth m c s) j) (d.comp contDiff_snd) r j x]
  simp only [Function.comp_apply]
  ring

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem signal_split (i : Fin 6) (α : ℝ) (pa : 0 < a) (pb : 0 < b)
    (t : ℝ) (h : t ∈ Icc 0 T) (G : Y → ℝ) (x : Y) :
    let F := speciesPhase r i t
    let V := speciesFlow r i t
    let k := rectangle a b
    let U := sweep F k
    let N := softRate α b
    changeRate k N F G V x =
      N x.2 * angular U x - fderiv ℝ U x (V x) + sweep G k x +
        driftError F k V x + ∑ j, rotation j (spinError F k N j) x := by
  have he := signal_error r i pa pb t h x
  simp only at he ⊢
  rw [changeRate,spin_split (species_local r i t) (rectangle_smooth _ _)
    (rectangle_compact pa pb) (softRate_bound α pb) (softRate_smooth _ _)
    (softRate_radial _ _) x,← he]
  ring

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
