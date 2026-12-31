/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthGradient

/-! # A width-independent lower bound from the outer current sheet -/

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

theorem kernel_int (v : Device τ β) (p : 0 < r) (z : Space) :
    Integrable (fun y => Mollifier.density r (z-y)) (sheets v) :=
  ((Mollifier.smooth r).continuous.comp (continuous_const.sub continuous_id)
    ).integrable_of_hasCompactSupport ((Mollifier.compact p).comp_homeomorph
      (Homeomorph.subLeft z))

theorem gradient_le (u : Traces v) (p : 0 < r) (z : Space) :
    ‖gradient (fraction r (outsideRegion v)) z‖ ≤
      ∫ y, Mollifier.density r (z-y) ∂sheets v := by
  have l := u.last
  have le : areaMeasure (outerFace v) ≤ sheets v := Measure.le_add_left le_rfl
  have j := weighed (μ:=areaMeasure (outerFace v)) p l.normal_continuous z
  have k := kernel_int v p z
  rw [gradient_fraction l p z,sheetCurrent]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae j.norm (k.mono_measure le) ?_).trans
      (integral_mono_measure le (ae_of_all _ fun _ => Mollifier.nonneg p _) k))
  filter_upwards [l.support] with y hy
  have g : ‖gradient u.g y‖ = 1 := by
    rw [l.front] at hy
    obtain ⟨q,rfl⟩ := hy
    rw [l.normal,(outerFace v).unit]
  exact (norm_smul _ _).trans_le (by rw [Real.norm_of_nonneg (Mollifier.nonneg p _),g,mul_one])

theorem projection (u : Traces v) (p : 0 < r) (z E : Space)
    {a : ℝ} (e : ∀ y ∈ ball z r, a ≤ ⟪E,u.weight y⟫) :
    a * (∫ y, Mollifier.density r (z-y) ∂sheets v) ≤
      ⟪E,sheetCurrent r (sheets v) u.weight z⟫ := by
  let G (y : Space) := Mollifier.density r (z-y) • u.weight y
  have i : Integrable G (sheets v) := by
    obtain ⟨M,a⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
      (Mollifier.compact p)
    exact u.integrable.bdd_smul M
      ((Mollifier.smooth r).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => a _)
  rw [sheetCurrent,← integral_inner i,← integral_const_mul]
  refine integral_mono ((kernel_int v p z).const_mul _) (i.const_inner E) ?_
  intro y
  change a * Mollifier.density r (z-y) ≤ ⟪E,Mollifier.density r (z-y) • u.weight y⟫
  rw [real_inner_smul_right,mul_comm a]
  by_cases j : y ∈ ball z r
  · exact mul_le_mul_of_nonneg_left (e y j) (Mollifier.nonneg p _)
  rw [Mollifier.zero p (show r ≤ ‖z-y‖ by
    rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j),zero_mul,zero_mul]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
