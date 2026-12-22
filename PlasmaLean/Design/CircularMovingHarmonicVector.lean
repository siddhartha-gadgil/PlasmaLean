/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingHarmonicExtension

/-! # Uniform Taylor bounds for bounded harmonic functions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

namespace HarmonicLift
open ContinuousMultilinearMap

open InnerProductSpace


theorem vector_extension {u : Space → Space} {x : Space} {R M : ℝ}
    (hu : HarmonicOnNhd u (ball x R)) (hm : ∀ y ∈ ball x R, ‖u y‖ ≤ M)
    (hr : 0 < R) : ∃ F : Vector3 → Vector3, AnalyticOnNhd ℂ F (ball (liftVector x) (R/1000)) ∧
    (∀ z ∈ ball (liftVector x) (R/1000), ‖F z‖ ≤ 2*M) ∧
    ∀ y ∈ ball x (R/1000), F (liftVector y) = liftVector (u y) := by
  have pm := (norm_nonneg _).trans (hm x (mem_ball_self hr))
  choose f a b e using fun i : Fin 3 =>
    extension (hu.comp_CLM (EuclideanSpace.proj i))
      (fun y hy => (PiLp.norm_apply_le (u y) i).trans (hm y hy)) hr
  refine ⟨fun z i => f i z, fun z hz => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · exact AnalyticAt.pi (fun i => a i z hz)
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => b i z hz)
  · exact funext (fun i => e i y hy)

end HarmonicLift
end Persist
end PlasmaLean.Circular.Construction.Flow
