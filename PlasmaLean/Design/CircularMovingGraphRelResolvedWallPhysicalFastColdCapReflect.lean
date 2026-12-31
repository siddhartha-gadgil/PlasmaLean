/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapNearest

/-! # A reflection bound for the mass at an interior point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem reflect_half (p : 0 < r) (m : MeasurableSet O) (z : Space)
    (h : ∀ v : Space, ‖v‖ < r → z-v ∈ O ∨ z-(-v) ∈ O) :
    1 ≤ 2 * fraction r O z := by
  let F : Space → ℝ := O.indicator (fun y => Mollifier.density r (z-y))
  have j : Integrable F := (Mollifier.shift p z).indicator m
  have i : Integrable (Mollifier.density r) :=
    (Mollifier.smooth r).continuous.integrable_of_hasCompactSupport (Mollifier.compact p)
  have c : ∀ v, Mollifier.density r v ≤ F (z-v) + F (z-(-v)) := by
    intro v
    have u : ∀ w : Space, 0 ≤ F w := indicator_nonneg (fun _ _ => Mollifier.nonneg p _)
    rcases lt_or_ge ‖v‖ r with a|a
    · rcases h v a with b|b
      · refine le_add_of_le_of_nonneg ?_ (u _)
        simp [F,b]
      exact le_add_of_nonneg_of_le (u _) (by
        rw [show F (z-(-v)) = Mollifier.density r (z-(z-(-v))) from indicator_of_mem b _]
        simp [Mollifier.density,height])
    rw [Mollifier.zero p a]
    exact add_nonneg (u _) (u _)
  have v := j.comp_sub_left z
  have w := integral_mono i (v.add v.comp_neg) c
  simp only [Pi.add_apply] at w
  rw [integral_add v v.comp_neg,integral_neg_eq_self (fun x => F (z-x)) volume,
    integral_sub_left_eq_self,Mollifier.probability p,← two_mul] at w
  unfold F at w
  rw [integral_indicator m] at w
  exact w

theorem nearby (p : 0 < r) (d : Bornology.IsBounded O) (m : MeasurableSet O)
    (x y : Space) : |fraction r O x - fraction r O y| ≤ (1.289/r)*‖x-y‖ := by
  have w (z : Space) (_ : z ∈ univ) : ‖fderiv ℝ (fraction r O) z‖ ≤ 1.289/r := by
    have q := warm p d m z
    rwa [gradient,LinearIsometryEquiv.norm_map,mul_comm,← le_div_iff₀ p] at q
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (smooth_fraction d p).differentiable (by simp) y)
    w (mem_univ y) (mem_univ x)

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
