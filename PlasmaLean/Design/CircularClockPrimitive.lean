/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTameSolver
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Clock integral along a straight trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology ENat

/-- Scaling the time interval to the unit interval avoids a case split
at zero time and retains every finite order of differentiability. -/
theorem clock_primitive_order {f : ℝ × ℝ → ℝ} {n : ℕ} (cf : ContDiff ℝ n f) (ι : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ => ∫ u in 0..p.2, f (p.1+u*ι,u)) := by
  let g := fun (p : ℝ × ℝ) (t : ℝ) => f (p.1+t*p.2*ι,t*p.2)
  have cg : ContDiff ℝ n (Function.uncurry g) :=
    cf.comp (f := fun y : (ℝ × ℝ) × ℝ => (y.1.1+y.2*y.1.2*ι,y.2*y.1.2)) (by fun_prop)
  have h : ContDiff ℝ n (fun p => ∫ t in (0:ℝ)..1, g p t) := by
    have hi := ContDiffOn.parametric_integral (μ := volume) (f := g) (𝕜 := ℝ)
      (n := (n : ℕ∞)) isOpen_univ (isCompact_Icc (a := (0:ℝ)) (b := 1)) Ioc_subset_Icc_self
      cg.contDiffOn measure_Ioc_lt_top.ne
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    simpa using contDiffOn_univ.mp hi
  have eq (p : ℝ × ℝ) : (∫ u in 0..p.2, f (p.1+u*ι,u)) =
      p.2 • ∫ t in (0:ℝ)..1, g p t := by
    simpa only [g,zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
        (fun u => f (p.1+u*ι,u)) p.2).symm
  simp_rw [eq]
  exact contDiff_snd.smul h

theorem clock_primitive {f : ℝ × ℝ → ℝ} (cf : ContDiff ℝ 17 f) (ι : ℝ) :
    ContDiff ℝ 17 (fun p : ℝ × ℝ => ∫ u in 0..p.2, f (p.1+u*ι,u)) :=
  clock_primitive_order (n := 17) cf ι

end PlasmaLean.Circular.Construction.Flow
