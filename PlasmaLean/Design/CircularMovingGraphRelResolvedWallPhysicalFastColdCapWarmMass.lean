/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapWarmField

/-! # Directional variation of the mollifier -/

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

theorem jet_mem (a : 0 < r) (v : Space) :
    Integrable (fun x => fderiv ℝ (Mollifier.density r) x v) :=
  (((Mollifier.smooth r).continuous_fderiv (by simp)).clm_apply continuous_const
    ).integrable_of_hasCompactSupport ((Mollifier.compact a).fderiv_apply (𝕜:=ℝ) v)

/-- A numerical bound uniform over all radii and directions. -/
theorem directional (a : 0 < r) (e : ‖n‖ = 1) :
    r * (∫ x, |fderiv ℝ (Mollifier.density r) x n|) ≤ 2.578 := by
  let V := fun x => Mollifier.density r x • stretch n x
  have q : ContDiff ℝ 1 (Mollifier.density r) := (Mollifier.smooth r).of_le (by simp)
  have i : ContDiff ℝ 1 V := q.smul (stretch_regular n)
  have k : HasCompactSupport V := (Mollifier.compact a).smul_right
  have d := integrable_fieldDiv i k.isCompact (fun x h => image_eq_zero_of_notMem_tsupport h)
  have j : Integrable (Mollifier.density r) := q.continuous.integrable_of_hasCompactSupport (Mollifier.compact a)
  have h := integral_mono (((jet_mem a n).abs.const_mul r).add d) (j.const_mul (2.578:ℝ))
    (fun x => show r * |fderiv ℝ (Mollifier.density r) x n| + fieldDiv V x ≤
      2.578 * Mollifier.density r x from by
        unfold V
        rw [fieldDiv_smul (q.differentiable one_ne_zero x)
          ((stretch_regular n).differentiable one_ne_zero x),stretch_div e]
        unfold QSRank.along
        linarith only [stretch_jet a x n])
  simp only [Pi.add_apply] at h
  rwa [integral_add ((jet_mem a n).abs.const_mul r) d,integral_fieldDiv_eq_zero i k,
    add_zero,integral_const_mul,integral_const_mul,Mollifier.probability a,mul_one] at h

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
