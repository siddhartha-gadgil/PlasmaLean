/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleGeometry
public import PlasmaLean.Design.CircularCoilParam
public import PlasmaLean.Design.CircularCoilCircle

/-! # Joint smoothness of the filament fields in a meridional disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Fields MeasureTheory Real
open scoped ContDiff Interval

def bundleField (μ : ℝ) (y u v w : Space) (R : ℝ) (p : DiskPoint) :=
  filamentField μ 1 (bundlePath y u v w R p) 0 (2*π)

theorem bundle_smooth (μ : ℝ) (y u v w : Space) (R : ℝ) {p : DiskPoint} {x : Space}
    (off : ∀ t, x ≠ bundlePath y u v w R p t) :
    ContDiffAt ℝ ∞ (Function.uncurry (bundleField μ y u v w R)) (p,x) := by
  let arg := fun q : (DiskPoint × Space) × ℝ =>
    q.1.2 - bundlePath y u v w R q.1.1 q.2
  let V := {q | arg q ≠ 0}
  have c : ContDiff ℝ ∞ arg := by unfold arg bundlePath ringPath; fun_prop
  have op : IsOpen V := isOpen_ne_fun c.continuous continuous_const
  have ci : ContDiffOn ℝ ∞ (inverseCube ∘ arg) V :=
    inverseCube_contDiffOn.comp c.contDiffOn (fun _ h => h)
  let vel := fun q : (DiskPoint × Space) × ℝ =>
    (R + q.1.1 0) • ((-sin q.2) • u + cos q.2 • v)
  have ct : ContDiff ℝ ∞ vel := by unfold vel; fun_prop
  have ker : ContDiffOn ℝ ∞ (fun q : (DiskPoint × Space) × ℝ =>
      filamentKernel (bundlePath y u v w R q.1.1) q.2 q.1.2) V := by
    simp only [filamentKernel_eq_cross_inverseCube,bundlePath,ring_deriv]
    exact (crossBilinear.contDiff.comp ct).contDiffOn.clm_apply ci
  have sm := param_smooth (a := 0) (b := 2*π) (x := (p,x)) op ker
    (fun t _ => sub_ne_zero.mpr (off t))
  exact (contDiffAt_const (c := μ * 1 / (4*π))).smul sm

end PlasmaLean.Circular.CoilControl
