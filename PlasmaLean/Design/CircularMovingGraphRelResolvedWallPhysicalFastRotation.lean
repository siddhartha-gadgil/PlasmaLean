/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCurve

/-! # Closure of momentum isotropy under strong phase limits -/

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
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Rotation or reflection in momentum only. -/
def reorient (A : Space ≃ₗᵢ[ℝ] Space) (z : Phase) : Phase :=
  (z.1,z.2.1,A z.2.2)

theorem preserves_phase (A : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (reorient A) ν ν :=
  (MeasurePreserving.id volume).prod
    ((MeasurePreserving.id Measure.count).prod A.measurePreserving)

def rotation (A : Space ≃ₗᵢ[ℝ] Space) : Square →ₗᵢ[ℝ] Square :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (preserves_phase A)

theorem rotation_ae (A : Space ≃ₗᵢ[ℝ] Space) (F : Square) :
    ⇑(rotation A F) =ᵐ[ν] fun z => F (z.1,z.2.1,A z.2.2) :=
  Lp.coeFn_compMeasurePreserving F (preserves_phase A)

theorem rotates {χ : Weight} (h : RadialTrial χ) (t : ℝ) (A : Space ≃ₗᵢ[ℝ] Space) :
    rotation A (curve h.test t) = curve h.test t := by
  apply Lp.ext
  refine (rotation_ae A _).trans (EventuallyEq.trans ?_ (curve_ae h.test t).symm)
  filter_upwards [(preserves_phase A).quasiMeasurePreserving.ae (curve_ae h.test t)]
    with z e
  exact e.trans (h.isotropic _ _ _ _ _ (A.norm_map _))

theorem rotation_closed {χ : ℕ → Weight} (h : ∀ n, RadialTrial (χ n)) {Y : Square} {t : ℝ}
    (l : Tendsto (fun n => curve (h n).test t) atTop (𝓝 Y)) (A : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ z ∂ν, Y (z.1,z.2.1,A z.2.2) = Y z := by
  have q := ((rotation A).continuous.tendsto Y).comp l
  have b : rotation A Y = Y :=
    tendsto_nhds_unique q (l.congr fun n => (rotates (h n) t A).symm)
  have j := (rotation_ae A Y).symm
  rw [b] at j
  exact j

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
