/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdFaceCost

/-! # The current paid by the measured jump and the transition pressure -/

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

variable {t ξ G : ℝ} {g : ℝ → ℝ}

def CurrentPrice (J : Gaps u) (g : ℝ → ℝ) (r G : ℝ) : Prop :=
  ∀ z : Space, g (fraction r (outsideRegion v) z) * (r *
    ‖sheetCurrent r (sheets v) u.weight z‖) ≤ G * J.pressure r z

theorem JumpCost.current (j : JumpCost J g r G) (h : Scale g C) (p : 0 < r)
    (e : 0 ≤ G) : CurrentPrice J g r G := by
  intro z
  have n := (h.bounds (Mollifier.range p (outsideRegion v) z)).1
  let a := g (fraction r (outsideRegion v) z)
  rcases (mass_nonnegative v p z).eq_or_lt with l|l
  · obtain ⟨B,_,i⟩ := u.bounded
    have d := jump_bound p z i
    rw [← l,mul_zero] at d
    rw [le_antisymm d (norm_nonneg _),mul_zero,mul_zero]
    exact mul_nonneg e (pressure_nonneg J p z)
  obtain ⟨M,i⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
    (Mollifier.compact p)
  have k := u.integrable.bdd_smul M
    (show AEStronglyMeasurable (fun y : Space => Mollifier.density r (z-y)) (sheets v) from
      ((Mollifier.smooth r).continuous.comp (continuous_const.sub continuous_id)
        ).aestronglyMeasurable)
    (Eventually.of_forall fun _ => i _)
  let X := a * (r * mass r (sheets v) z)
  have x : 0 ≤ X := mul_nonneg n.le (mul_nonneg p.le l.le)
  have q : X * ‖sheetCurrent r (sheets v) u.weight z‖ ≤
      G * J.pressure r z * mass r (sheets v) z := by
    rw [sheetCurrent,mass,Mollifier.average]
    apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) x).trans
    rw [← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae (k.norm.const_mul X) ((kernel_int v p z).const_mul _) ?_
    filter_upwards [u.support] with y hy
    change X * ‖Mollifier.density r (z-y) • u.weight y‖ ≤
      G * J.pressure r z * Mollifier.density r (z-y)
    rw [norm_smul,Real.norm_of_nonneg (Mollifier.nonneg p _),mul_comm
      (Mollifier.density r (z-y)),← mul_assoc]
    by_cases t : y ∈ ball z r
    · exact mul_le_mul_of_nonneg_right (j z y hy t) (Mollifier.nonneg p _)
    rw [Mollifier.zero p (show r ≤ ‖z-y‖ by rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt t),
      mul_zero,mul_zero]
  apply le_of_mul_le_mul_right _ l
  unfold X a at q
  linarith only [q]

theorem PatchControl.current (d : PatchControl J r t ξ) (h : Scale g C) (p : 0 < r)
    (a : ξ ∈ Icc (0:ℝ) 57.6) (b : 0 < t) (e : 0 ≤ G) (c : K^2 ≤ (t*G)^2*(57.6-ξ))
    (k : 53 ≤ K) (i : C^2 ≤ K^2 * 0.75) : CurrentPrice J g r G :=
  (d.cost h p a b e c
    (h.inner_price (innerFace v).regular.bd v.v.dom.oi.measurableSet p (by linarith))
    (h.outer_price (outerFace v).regular.bd v.v.dom.oo.measurableSet p k i)).current h p e

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
