/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressPhysics

/-! # Classical pressure and Maxwell stress balance throughout the physical vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

theorem corrected_div (h : Tubes P r) (s : Correction J r M S)
    (b : ∀ x ∈ closure v.W, ∀ e, fieldDiv (fun y => S y e) x = -⟪P.total r x,e⟫)
    (m : x ∈ closure v.W) (e : Space) : fieldDiv (corrected J r S e) x = 0 := by
  have a : DifferentiableAt ℝ (fun y => Residual.stress J r y e) x :=
    (row_diff ((pressure_smooth J h.positive).of_le (by simp) |>.contDiffAt)
      (vessel_field h.positive m).1 e).differentiableAt one_ne_zero
  have d := (s.smooth e).differentiable (by simp) x
  have i (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
    simp [divOp,Finset.sum_add_distrib]
  change fieldDiv ((fun y => Residual.stress J r y e)+(fun y => S y e)) x = 0
  rw [fieldDiv,fderiv_add a d,i,← fieldDiv,← fieldDiv,h.divergence m,b x m,add_neg_cancel]

/-- No asymptotic error in the row divergences. This is an instantaneous
identity for the actual phase space integral of the launch. -/
theorem balance (d : SpatialLaunch z q Rₘ C K (gas v w L) (J.state w L S))
    (p : 0 < w) (l : 0 < L) (s : Correction J (w/L) M S) (h : Tubes P (w/L))
    (b : ∀ x ∈ closure v.W, ∀ e, fieldDiv (fun y => S y e) x = -⟪P.total (w/L) x,e⟫)
    (m : x ∈ expand L (closure v.W)) (e : Space) :
    fieldDiv (totalRow (launch z q (J.state w L S)) (magnetic v w L) e) x = 0 := by
  have a (F : Space → Space) :
      fieldDiv (fun y => F (L⁻¹ • y)) x = L⁻¹ * fieldDiv F (L⁻¹ • x) := by
    rw [fieldDiv,fderiv_comp_smul]
    simp [fieldDiv,divOp,Finset.mul_sum]
  rw [physical_row d p l s,a,corrected_div h s b m,mul_zero]

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
