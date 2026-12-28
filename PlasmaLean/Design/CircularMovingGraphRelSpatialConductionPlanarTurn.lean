/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCut

/-! # Half-turn symmetry of the free launch and its odd probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Bath.AngleTest

/-- Rotation by π around the normal axis. It reverses the two
tangential velocities and preserves the incoming side of every ray. -/
def halfTurn : Space ≃ₗᵢ[ℝ] Space := (Perturb.flip 0).trans (Perturb.flip 1)

theorem turn_cross (u v : Space) : halfTurn (cross u v) = cross (halfTurn u) (halfTurn v) := by
  ext j
  fin_cases j <;> simp [halfTurn,Perturb.flip_apply,cross,cross_apply] <;> ring

theorem turn_normal (i : Fin 6) (p : Space) :
    V (masses i) (halfTurn p) 2 = V (masses i) p 2 := by
  simp only [V,Collision.H,LinearIsometryEquiv.norm_map,PiLp.smul_apply]
  simp [halfTurn,Perturb.flip_apply]

theorem turn_transverse (i : Fin 6) (p : Space) :
    V (masses i) (halfTurn p) 1 = -V (masses i) p 1 := by
  simp only [V,Collision.H,LinearIsometryEquiv.norm_map,PiLp.smul_apply]
  simp [halfTurn,Perturb.flip_apply]

theorem turn_ballistic (a : Launch l L) (b : Launch r₀ L)
    (i : Fin 6) (z : ℝ × ℝ) (p : Space) :
    ballistic l r₀ i z (halfTurn p) = ballistic l r₀ i z p := by
  simp only [ballistic,Pi.add_apply,stream,turn_normal,
    a.radial i _ _ (halfTurn.norm_map p),b.radial i _ _ (halfTurn.norm_map p)]

theorem odd_lap {f : Space → ℝ} (c : ContDiff ℝ ∞ f)
    (odd : ∀ p, f (halfTurn p) = -f p) (p : Space) :
    lap f (halfTurn p) = -lap f p := by
  rw [← Sheet.lap_rotate halfTurn turn_cross c p,show (fun x => f (halfTurn x)) =
    (fun x => -f x) from funext odd]
  have h (g : Space → ℝ) (i : Fin 3) :
      rot i (fun p => -g p) = fun p => -rot i g p := by
    funext q
    simp [rot,curve,Function.comp_def]
  simp only [lap_eq,h,Finset.sum_neg_distrib]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
