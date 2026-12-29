/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterGeometry

/-! # Relative compression and its exact radial derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


/-- Compression per unit reference pressure and volume at the comparison exponent. -/
def thermal (s : ℝ) := 2*((1+s)^3-1 + 3*((1+s)⁻¹-1))

@[simp] theorem thermal_zero : thermal 0 = 0 := by norm_num [thermal]

theorem thermal_bound (p : 0 < 1+s) : 4*s^2 ≤ thermal s := by
  have f : thermal s = 4*s^2 + 2*s^2*((1+s)^2+3)/(1+s) := by
    unfold thermal
    field_simp
    ring
  rw [f]
  exact le_add_of_nonneg_right (by positivity)

theorem thermal_rate (p : 0 < 1+s) :
    HasDerivAt thermal (6*((1+s)^2 - (1+s)⁻¹^2)) s := by
  have h : HasDerivAt (fun x : ℝ => 1+x) 1 s := (hasDerivAt_id' s).const_add 1
  have u := (((h.pow 3).sub_const 1).add (((h.inv p.ne').sub_const 1).const_mul 3)).const_mul 2
  convert u using 1
  · rfl
  norm_num [div_eq_mul_inv, inv_pow]
  ring

theorem heat_scale (p : 0 < 1+s) (b : ℝ) :
    heat b (4/3) ((1+s)^3) 1 = b * thermal s := by
  rw [heat,one_div,← inv_pow,pressure_scale p,thermal]
  field_simp
  ring

theorem Ray.compression (a : Ray E W R V δ M) (hs : s ∈ Ioo (-δ) δ)
    (o : IsOpen E) (m : D ⊆ E) (d : MeasurableSet D) (p : ℝ) :
    (∫ x in D, Nonlinear.compression (s • V) (fun _ => 1) p (4/3) x) =
      volume.real D * (p * thermal s) := by
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_congr_fun d
  intro x hx
  rw [Nonlinear.compression,a.jac hs o (m hx)]
  exact heat_scale (a.scale _ hs) p

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
