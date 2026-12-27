/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierBand
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointSupport

/-! # Truncating a smooth weight away from zero momentum -/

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

/-- The one-point factor before multiplication by the time window and
spatial cutoff. Smoothness at zero momentum is unnecessary. -/
structure Factor (T P L : ℝ) (v : ℝ → ℝ) (G : (ℝ × ℝ) × Space → ℝ) : Prop where
  smooth : ∀ x p, 0 < ‖p‖ → ContDiffAt ℝ ∞ G (x,p)
  nonneg : ∀ t ∈ Icc 0 T, ∀ y : Y, 0 ≤ G ((t,y.1),y.2)
  major : ∀ t ∈ Icc 0 T, ∀ y : Y, G ((t,y.1),y.2) ≤ 2 * beta y.1 * v ‖y.2‖
  angle : ∀ t ∈ Icc 0 T, ∀ y : Y, 0 < ‖y.2‖ → ‖y.2‖ ≤ P → ∀ j,
    |rot j (fun q => G ((t,y.1),q)) y.2| ≤ G ((t,y.1),y.2)*L*‖y.2‖^2

structure Terminal (T : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  range : ∀ t ∈ Icc 0 T, ψ t ∈ Icc (0:ℝ) 1
  stop : ψ T = 0

def cut (η Z P : ℝ) (ψ : ℝ → ℝ) (G : (ℝ × ℝ) × Space → ℝ) (t : ℝ) (y : Y) :=
  ψ t * Radial.ringCut Z P (2*η) y * G ((t,y.1),y.2)

variable {T η Z P L : ℝ} {v ψ : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

theorem cut_smooth (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) :
    ContDiff ℝ ∞ (Function.uncurry (cut η Z P ψ G)) := by
  have c := (Radial.annulus z r (show 0 < 2*η by positivity))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x.2.2 = 0
  · have m : ∀ᶠ y : ℝ × Y in 𝓝 x, ‖y.2.2‖ < 2*η :=
      continuous_snd.snd.norm.continuousAt.eventually
        (gt_mem_nhds (by simp only [h,norm_zero]; positivity))
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (m.mono fun y g => by simp [Function.uncurry,cut,c.off y.2 g])
  have f : ContDiff ℝ ∞ (fun y : ℝ × Y => ((y.1,y.2.1),y.2.2)) := by fun_prop
  exact ((j.smooth.comp contDiff_fst).contDiffAt.mul
    (c.smooth.comp contDiff_snd).contDiffAt).mul
      ((a.smooth _ _ (norm_pos_iff.mpr h)).comp x f.contDiffAt)

theorem cut_low (p : 0 < η) {t : ℝ} {y : Y}
    (h : cut η Z P ψ G t y ≠ 0) : 2*η < ‖y.2‖ := by
  by_contra! l
  apply h
  have m := Radial.one (s:=2*η) (t:=‖y.2‖) (by positivity) (by simpa using l)
  simp [cut,Radial.ringCut,Radial.rad,m]

theorem cut_rotation (a : Factor T (2*P) L v G) (j : Terminal T ψ)
    (p : 0 < η) (z : 0 < Z) (r : 0 < P) (t : ℝ) (y : Y) (i : Fin 3) :
    rotation i (cut η Z P ψ G t) y = ψ t * Radial.ringCut Z P (2*η) y *
      rot i (fun q => G ((t,y.1),q)) y.2 := by
  have c : ContDiff ℝ ∞ (cut η Z P ψ G t) :=
    (cut_smooth a j p z r).comp (contDiff_const.prodMk contDiff_id)
  rw [rotation_eq c]
  have k : AngleTest.curve (fun q => cut η Z P ψ G t (y.1,q)) i y.2 =
      fun s => ψ t * Radial.ringCut Z P (2*η) y *
        AngleTest.curve (fun q => G ((t,y.1),q)) i y.2 s := by
    funext s
    have m : ‖AngleTest.orbit i y.2 s‖ = ‖y.2‖ := (axisRotation i s).norm_map _
    simp only [AngleTest.curve,Function.comp_def,cut,Radial.ringCut,Radial.rad,Radial.line,m]
  rw [rot,k,deriv_const_mul_field,rot]

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
