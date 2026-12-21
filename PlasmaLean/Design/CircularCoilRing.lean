/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilParam
public import PlasmaLean.Design.CircularCoilQuotient
public import PlasmaLean.Design.CircularCoilMoment
public import PlasmaLean.Design.CircularCoilDipole

/-! # Smooth extension of the normalized Biot–Savart field of a shrinking loop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable (μ : ℝ) (y u v : Space)

def angularKernel (p : (ℝ × Space) × ℝ) :=
  cross ((-sin p.2) • u + cos p.2 • v) (inverseCube (p.1.2 - ringPath y u v p.1.1 p.2))

def angularField (r : ℝ) (x : Space) :=
  (μ/(4*π)) • ∫ t in (0:ℝ)..2*π, angularKernel y u v ((r,x),t)

def safeRing : Set ((ℝ × Space) × ℝ) :=
  {p | p.1.2 - ringPath y u v p.1.1 p.2 ≠ 0}

theorem safeRing_open : IsOpen (safeRing y u v) := by
  unfold safeRing ringPath
  exact isOpen_ne_fun (by fun_prop) continuous_const

theorem angularKernel_smooth : ContDiffOn ℝ ∞ (angularKernel y u v) (safeRing y u v) := by
  let arg := fun p : (ℝ × Space) × ℝ => p.1.2 - ringPath y u v p.1.1 p.2
  have c : ContDiff ℝ ∞ arg := by unfold arg ringPath; fun_prop
  have ci : ContDiffOn ℝ ∞ (inverseCube ∘ arg) (safeRing y u v) :=
    inverseCube_contDiffOn.comp c.contDiffOn (fun _ h => h)
  have ct : ContDiff ℝ ∞ (fun p : (ℝ × Space) × ℝ => (-sin p.2) • u + cos p.2 • v) :=
    by fun_prop
  exact (crossBilinear.contDiff.comp ct).contDiffOn.clm_apply ci

theorem angular_zero (x : Space) : angularField μ y u v 0 x = 0 := by
  simp only [angularField,angularKernel,ringPath,zero_smul,add_zero,ring_zero,smul_zero]

theorem divided_regular {x : Space} (hx : x ≠ y) :
    ContDiffAt ℝ ∞ (Function.uncurry (divided (angularField μ y u v))) (0,x) := by
  apply divided_smooth _ (angular_zero μ y u v)
  have sm := param_smooth (a := 0) (b := 2*π) (x := (0,x))
    (safeRing_open y u v) (angularKernel_smooth y u v)
    (fun t _ => by simp [safeRing,ringPath,sub_ne_zero.mpr hx])
  exact (contDiffAt_const (c := μ/(4*π))).smul sm

theorem angular_derivative {x : Space} (hx : x ≠ y) :
    HasDerivAt (fun r => angularField μ y u v r x)
      ((μ/(4*π)) • (π • (-fderiv ℝ inverseCube (x-y) (cross u v)))) 0 := by
  let A := fderiv ℝ inverseCube (x-y)
  let T := fun p : ℝ × ℝ => ((p.1,x),p.2)
  have ct : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have h := (angularKernel_smooth y u v).comp ct.contDiffOn
    (mapsTo_preimage T (safeRing y u v))
  rw [← dipole_formula u v (sub_ne_zero.mpr hx), ← ring_moment u v]
  refine HasDerivAt.const_smul (f := fun r => ∫ t in (0:ℝ)..2*π, angularKernel y u v ((r,x),t)) (μ/(4*π)) ?_
  apply param_deriv ((safeRing_open y u v).preimage ct.continuous) h
  · intro t _
    simp [T,safeRing,ringPath,sub_ne_zero.mpr hx]
  intro t _
  let w := cos t • u + sin t • v
  let l := crossBilinear ((-sin t) • u + cos t • v)
  have dr : HasDerivAt (fun r : ℝ => x - (y + r • w)) (-w) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y).const_sub x)
  have di : HasFDerivAt inverseCube A (x - (y + (0:ℝ) • w)) := by
    rw [zero_smul,add_zero]
    exact ((inverseCube_contDiffOn.contDiffAt
      ((isOpen_ne (x := (0:Space))).mem_nhds (sub_ne_zero.mpr hx))).differentiableAt
        (by simp)).hasFDerivAt
  have dd := di.comp_hasDerivAt 0 dr
  have dl := l.hasFDerivAt.comp_hasDerivAt 0 dd
  exact dl

end PlasmaLean.Circular.CoilControl
