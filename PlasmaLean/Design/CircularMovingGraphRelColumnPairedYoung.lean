/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedLawActual
public import PlasmaLean.Design.CircularMovingGraphRelColumnEntropyYoung
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeight

/-! # Absorption for unequal angular rates and the differentiated weight -/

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

namespace Absorption

variable {W G ν r δ L : ℝ}

theorem mixed (h : 0 < r) (p : 0 < ν) (A Y : ℝ) :
    A * ν * r * Y ≤ ν / r * Y^2 + A^2 * (r^3*ν) := by
  field_simp
  nlinarith only [sq_nonneg (Y - A*r^2),sq_nonneg Y,sq_nonneg (A*r^2)]

theorem rate_weight (h : 0 < r) (p : 0 < ν) (d : ℝ) (a : 0 ≤ W) (l : 0 ≤ L)
    (k : |G| ≤ W*L*r^2) (b : |δ| ≤ 14*ν/r) (Y : ℝ) :
    |δ * G * n r d * Y| ≤ W * (ν/r * Y^2 + (14*L)^2 * (r^3*ν)) := by
  rw [abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ 14*ν/r * (W*L*r^2) * 1 * |Y| := by gcongr; exact n_bound h d
    _ = W * (14*L * ν * r * |Y|) := by field_simp
    _ ≤ _ := by
      simpa only [sq_abs] using mul_le_mul_of_nonneg_left (mixed h p (14*L) |Y|) a

theorem floor_weight (h : 0 < r) (d : ℝ) (a : 0 ≤ W) (l : 0 ≤ L)
    (k : |G| ≤ W*L*r^2) (E : ℝ) :
    |G * m r d * E / r^2| ≤ W*(L*|E|) := by
  have mp := (m_mem h d).1
  rw [abs_div,abs_pow,sq_abs,abs_mul,abs_mul,abs_of_pos (m_mem h d).1]
  calc
    _ ≤ W*L*r^2 * 1 * |E| / r^2 := by gcongr; exact (m_mem h d).2
    _ = _ := by field_simp

theorem error_weight (h : 0 < r) (d : ℝ) (a : 0 ≤ W) (l : 0 ≤ L)
    (k : |G| ≤ W*L*r^2) (Z : ℝ) :
    |Z * G * n r d| ≤ W*(L*r^2*|Z|) := by
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |Z| * (W*L*r^2)*1 := by gcongr; exact n_bound h d
    _ = _ := by ring

theorem error_hessian (h : 0 < r) (p : 0 < ν) (d X Z : ℝ) :
    |curvature r d * X * Z| ≤ ν * curvature r d * X^2 / 2 + r/ν * Z^2 := by
  have j := curvature_pos h d
  rw [abs_mul,abs_mul,abs_of_pos j]
  have u := mul_le_mul_of_nonneg_right (curvature_le h d) (sq_nonneg Z)
  field_simp
  have e := sq_nonneg (ν * |X| - |Z|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at e
  linarith only [u,mul_nonneg j.le e,mul_nonneg j.le (sq_nonneg Z)]

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
