/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonFixed

/-! # Pointwise magnetic error and signed pressure difference on the whole pulse -/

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

variable {w} {D : Set Space} {C δ : ℝ}

include pl in
theorem size (k : ℝ) (ht : 0 ≤ t) :
    L * |Homology.a (k/L) t - 1| = |k| * t := by
  rw [Homology.a,add_sub_cancel_left,abs_mul,abs_div,abs_of_pos pl,abs_of_nonneg ht,
    ← mul_assoc,mul_div_cancel₀ _ pl.ne']

include pl in
theorem small (m : |k| * 10 ≤ L*δ) (ht : t ∈ Icc (0:ℝ) 10) :
    Homology.a (k/L) t ∈ closedBall (1:ℝ) δ := by
  rw [Metric.mem_closedBall,Real.dist_eq,← mul_le_mul_iff_right₀ pl,size pl k ht.1]
  exact (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans m

theorem Bounds.point (b : Bounds w D δ C) (h : RadialPulse w L ρ σ T ε η (k/L) P)
    (ten : 10 ≤ T) (m : |k| * 10 ≤ L*δ) (ht : t ∈ Icc (0:ℝ) 10)
    (hx : x ∈ Dilation.back L ⁻¹' D) :
    x ∈ P t '' (Dilation.back L ⁻¹' core w.v.R w.v.z) ∧
    L * ‖field w L P t x - w.v.field w.H (Dilation.back L x)‖ ≤ C * |k| * t ∧
    coefficient (Homology.a (k/L) t) ∈ Icc (1/16:ℝ) 240 ∧
    L * (512696.52288 - pressure P t x) =
      512696.52288 * coefficient (Homology.a (k/L) t) * k * t := by
  have j := small h.length m ht
  have d : Dilation.back L x ∈ closure D := subset_closure hx
  have v := b.tube (mk_mem_prod j d)
  obtain ⟨u,g,f⟩ := fixed_point h ⟨ht.1,ht.2.trans ten⟩ rfl v
  refine ⟨u,?_,coefficient_mem v.1,f⟩
  rw [g]
  apply (mul_le_mul_of_nonneg_left (b.error _ j _ d) h.length.le).trans_eq
  rw [mul_left_comm,size h.length k ht.1,mul_assoc]

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
