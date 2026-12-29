/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonWindow

/-! # Exact pressure deficit and two-sided bounds in the moving core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space} {K : Set Space} {x : Space}

def pressure (P : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  (512696.52288 : ℝ) * density (P t) x ^ ((4:ℝ)/3)

def coefficient (r : ℝ) := (r^3 + r^2 + r + 1) / r^4

theorem coefficient_mem {r : ℝ} (hr : r ∈ Icc (1/2:ℝ) 2) :
    coefficient r ∈ Icc (1/16:ℝ) 240 := by
  have p : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have a := pow_le_pow_left₀ p.le hr.2 4
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr.1 4
  unfold coefficient
  constructor
  · rw [le_div_iff₀ (pow_pos p _)]
    linarith only [a,p,pow_pos p 3,sq_nonneg r]
  rw [div_le_iff₀ (pow_pos p _)]
  linarith only [b,hr.2,pow_le_pow_left₀ p.le hr.2 2,pow_le_pow_left₀ p.le hr.2 3]

theorem fourth {r : ℝ} (p : 0 < r) :
    1 - (r⁻¹ ^ 3)^((4:ℝ)/3) = coefficient r * (r-1) := by
  rw [Homology.pressure_scale p,coefficient]
  field_simp
  ring

theorem discrepancy (h : RadialPulse w L ρ σ T ε η (k/L) P)
    (ht : t ∈ Icc 0 T) (hx : x ∈ Dilation.back L ⁻¹' core w.v.R w.v.z) :
    L * (512696.52288 - pressure P t (P t x)) =
      512696.52288 * coefficient (Homology.a (k/L) t) * k * t := by
  have d := (h.dilation _ ht x (subset_closure hx)).2.1
  have p : 0 < Homology.a (k/L) t := lt_of_lt_of_le (by norm_num) (h.scale t ht)
  have n : L ≠ 0 := h.length.ne'
  rw [pressure,d,← mul_one_sub,fourth p,Homology.a,add_sub_cancel_left]
  field_simp

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
