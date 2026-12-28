/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatProfile

/-! # Principal angular diffusion and the integrable remainder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath

variable {W D V : Space → ℝ} {m : ℝ} {p : Space}

private theorem affine_rot {f : Space → ℝ} (h : ContDiff ℝ ∞ f)
    (a b : ℝ) (i : Fin 3) (p : Space) :
    rot i (fun y => a+b*f y) p = b*rot i f p :=
  ((rot_path h i p).const_mul b |>.const_add a).deriv

private theorem affine_rot_twice {f : Space → ℝ} (h : ContDiff ℝ ∞ f)
    (a b : ℝ) (i : Fin 3) (p : Space) :
    rot i (rot i (fun y => a+b*f y)) p = b*rot i (rot i f) p := by
  rw [funext (affine_rot h a b i)]
  have l : ContDiff ℝ ∞ (rot i f) := rot_smooth (n:=∞) (by simpa using h) _
  exact ((rot_path l i p).const_mul b).deriv

theorem profile_turn (w : ContDiff ℝ ∞ W) (d : ContDiff ℝ ∞ D)
    (v : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < D p) (pb : 0 < b)
    (ps : 0 ≤ s) (y : ℝ) (i : Fin 3) (p : Space) :
    rot i (rot i (profile W D V s b y)) p =
      W p * s^2 * second (variance D s b p) (shift V s y p) * (rot i V p)^2 +
        residual (rotations W D V i p) s (variance D s b p) (shift V s y p) := by
  have a : ContDiff ℝ ∞ (variance D s b) := contDiff_const.add (contDiff_const.mul d)
  have v₁ : ContDiff ℝ ∞ (shift V s y) := contDiff_const.add (contDiff_const.mul v)
  unfold profile
  rw [curvature_rot w a v₁ (variance_pos pos pb s)]
  have j : rot i (variance D s b) p = s^3 * rot i D p := by
    unfold variance
    rw [affine_rot d,cubic_eq ps]
  have k : rot i (rot i (variance D s b)) p = s^3 * rot i (rot i D) p := by
    unfold variance
    rw [affine_rot_twice d,cubic_eq ps]
  have l : rot i (shift V s y) p = s * rot i V p := affine_rot v y s i p
  have t : rot i (rot i (shift V s y)) p = s * rot i (rot i V) p :=
    affine_rot_twice v y s i p
  simp [j,k,l,t,curvature,residual,rotations]
  ring

theorem profile_lap (w : ContDiff ℝ ∞ W) (d : ContDiff ℝ ∞ D)
    (pm : 0 < m) (pos : ∀ p, 0 < D p) (pb : 0 < b)
    (ps : 0 ≤ s) (y : ℝ) (p : Space) :
    AngleTest.lap (profile W D (normal m) s b y) p =
      W p * s^2 * second (variance D s b p) (shift (normal m) s y p) * dispersion m p +
        ∑ i, residual (rotations W D (normal m) i p) s (variance D s b p)
          (shift (normal m) s y p) := by
  rw [lap_eq]
  simp_rw [profile_turn w d (normal_smooth pm) pos pb ps]
  rw [Finset.sum_add_distrib,dispersion,Finset.mul_sum]

theorem profile_lap_zero (h : W =ᶠ[𝓝 p] (fun _ => 0)) (D V : Space → ℝ) (s b y : ℝ) :
    AngleTest.lap (profile W D V s b y) p = 0 := by
  have j (i : Fin 3) : AngleTest.curve (profile W D V s b y) i p =ᶠ[𝓝 0] (fun _ => 0) := by
    have c := (orbit_tangent i p).continuousAt.tendsto
    rw [orbit_zero] at c
    filter_upwards [c.eventually h] with t e
    simp [AngleTest.curve,profile,e]
  unfold AngleTest.lap
  apply Finset.sum_eq_zero
  intro i _
  rw [((j i).deriv).deriv_eq]
  simp

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
