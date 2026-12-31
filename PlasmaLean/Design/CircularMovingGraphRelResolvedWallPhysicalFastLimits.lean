/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialDrive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCylinder

/-! # A bounded transport envelope for every smooth radial trial -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


variable {χ : Weight}
namespace RadialTrial

theorem tube (h : RadialTrial χ) :
    ∃ R > (0:ℝ), ∀ i z, ‖fderiv ℝ (χ i) z‖ ≤ R ∧
      (fderiv ℝ (χ i) z ≠ 0 → ‖z‖ ≤ R) := by
  choose C u using fun i => ((h.compact i).fderiv ℝ).exists_bound_of_continuous
    ((h.smooth i).continuous_fderiv one_ne_zero)
  choose N v using fun i => ((h.compact i).fderiv ℝ).isCompact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  refine ⟨1 + ‖C‖ + ‖N‖, by positivity, fun i z => ⟨?_, fun e => ?_⟩⟩
  · have a := (u i z).trans ((le_abs_self _).trans (norm_le_pi_norm C i))
    linarith only [a, norm_nonneg N]
  · have a := (v i z (subset_tsupport _ e)).trans
      ((le_abs_self _).trans (norm_le_pi_norm N i))
    change ‖z‖ ≤ ‖N‖ at a
    linarith only [a, norm_nonneg C]

theorem time_cont (h : RadialTrial χ) (t : ℝ) : Continuous (timeSlope χ t) := by
  let u : Weight := fun i z => fderiv ℝ (χ i) z (1, 0, 0)
  have k : Test u := by
    refine ⟨fun i => ((h.smooth i).continuous_fderiv one_ne_zero).clm_apply continuous_const,
      fun i => ?_⟩
    apply HasCompactSupport.of_support_subset_isCompact ((h.compact i).fderiv ℝ).isCompact
    intro z hz
    by_contra f
    exact hz (by simp [u, image_eq_zero_of_notMem_tsupport f])
  exact k.eval_cont t

theorem magnetic_free (h : RadialTrial χ) (m q : Fin 6 → ℝ) (E B : Flight.Field)
    (t : ℝ) (x : Space) (i : Fin 6) (p : Space) :
    drag χ m q E B t (x, i, p) = -fderiv ℝ (χ i) (t, x, p)
      (0, Average.V (m i) p, q i • E.val t x) := by
  rw [h.drag_normal m q E B t x i (p := p) rfl,
    h.normal i t x (Average.V (m i) p) (q i • E.val t x) (p := p) rfl,
    real_inner_smul_right]
  rfl

end RadialTrial
end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
