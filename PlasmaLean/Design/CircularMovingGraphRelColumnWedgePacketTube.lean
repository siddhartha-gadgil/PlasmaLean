/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketEarly
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestLift

/-! # The compact spatial test and the true tangential derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def spatial (ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) (x : Space) :=
  ρ (x 2) * χ (lateral x)

def tube (θ ρ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) (y : ℝ × Space) :=
  θ y.1 * spatial ρ χ y.2

variable {T : ℝ} {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem lateral_bound (x : Space) : ‖lateral x‖ ≤ ‖x‖ := by
  have v := stack_norm (lateral x) (x 2)
  rw [stack_lateral] at v
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (x 2)]) (norm_nonneg _)

theorem spatial_smooth (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) :
    ContDiff ℝ ∞ (spatial ρ χ) := by
  have a : ContDiff ℝ ∞ (fun x : Space => x 2) :=
    (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).contDiff
  have b : ContDiff ℝ ∞ lateral :=
    lateralPart.contDiff.comp (show ContDiff ℝ ∞ (fun x : Space => ((0:ℝ),x)) by fun_prop)
  exact (c.1.comp a).mul (k.1.comp b)

theorem spatial_compact (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) :
    HasCompactSupport (spatial ρ χ) := by
  have j : Continuous (Function.uncurry stack) :=
    Lateral.split.symm.continuous.comp
      (by fun_prop : Continuous (WithLp.toLp 2 : Cone.Tangent × ℝ → _))
  apply HasCompactSupport.of_support_subset_isCompact ((k.2.1.prod c.2.1).image j)
  intro x a
  exact ⟨(lateral x,x 2),⟨subset_tsupport _ (right_ne_zero_of_mul a),
    subset_tsupport _ (left_ne_zero_of_mul a)⟩,stack_lateral x⟩

theorem spatial_bound (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ) (x : Space) :
    spatial ρ χ x ∈ Icc 0 (Cone.beta (lateral x)) :=
  ⟨mul_nonneg (c.2.2.1 _).1 (k.2.2 _).1,
    (mul_le_of_le_one_left (k.2.2 _).1 (c.2.2.1 _).2).trans (k.2.2 _).2.1⟩

theorem tube_smooth (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ)
    (k : Cone.TangentTest χ) : ContDiff ℝ ∞ (tube θ ρ χ) :=
  (a.smooth.comp contDiff_fst).mul ((spatial_smooth c k).comp contDiff_snd)

theorem tube_compact (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ)
    (k : Cone.TangentTest χ) : HasCompactSupport (tube θ ρ χ) := by
  apply HasCompactSupport.of_support_subset_isCompact (a.compact.prod (spatial_compact c k))
  intro y h
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩

theorem tube_nonneg (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ)
    (k : Cone.TangentTest χ) (y : ℝ × Space) : 0 ≤ tube θ ρ χ y :=
  mul_nonneg (a.nonneg _) (spatial_bound c k _).1

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
