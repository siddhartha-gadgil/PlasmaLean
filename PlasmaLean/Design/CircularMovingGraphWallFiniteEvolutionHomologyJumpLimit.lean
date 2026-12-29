/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpThin

/-! # All inertial terms disappear in the thin collar limit -/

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

namespace Jump

variable {r μ p ρ γ t : ℝ} {P : ℝ → Space ≃ₜ Space} {D Ω : Set Space}
    {V X B : Space → Space} {c x : Space}


theorem Thin.inertia {K : Set Space} {V : ℕ → Space → Space} (h : Thin Ω K V)
    (null : volume K = 0) (b : IsCompact (closure D)) (a : Regular P) (t : ℝ) :
    Tendsto (fun n => ∫ x in D, ⟪V n x,acceleration P t x⟫) atTop (𝓝 0) := by
  have g : Continuous (acceleration P t) :=
    (continuous_acceleration a).comp (continuous_const.prodMk continuous_id)
  have l : IntegrableOn (fun x => ‖x‖ * ‖acceleration P t x‖) D :=
    ((continuous_norm.mul g.norm).continuousOn.integrableOn_compact b).mono_set subset_closure
  have i : ∀ n, ∀ᵐ x ∂volume.restrict D, ‖⟪V n x,acceleration P t x⟫‖ ≤
      ‖x‖ * ‖acceleration P t x‖ := fun n => Eventually.of_forall fun x =>
    (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (h.bounded n x) (norm_nonneg _))
  have j : ∀ᵐ x ∂volume.restrict D, Tendsto (fun n => ⟪V n x,acceleration P t x⟫) atTop (𝓝 0) := by
    have n : ∀ᵐ x ∂volume, x ∉ K := ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using null)
    filter_upwards [ae_restrict_of_ae n] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [h.zero x hx] with n hn
    rw [hn,inner_zero_left]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) _ (fun n => ((h.smooth n).continuous.inner g).aestronglyMeasurable)
    l i j

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
