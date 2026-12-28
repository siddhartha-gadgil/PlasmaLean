/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossPieces

/-! # A finite positive flux from subdivision with vanishing relative error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


namespace Aperture


/-- A one-sided difference quotient has a right limit when the cost
of concatenation is subadditive up to a vanishing relative error. -/
theorem fine_limit {K a : ℝ} (pa : 0 < a) (pk : 0 ≤ K) {f : ℝ → ℝ}
    (bound : ∀ h ∈ Icc 0 a, f h ∈ Icc 0 (K*h))
    (fine : ∀ e : ℝ, 0 < e → ∀ᶠ s in 𝓝[>] (0:ℝ), Refines f s e) :
    let g := fun h => f h / h
    Tendsto g (𝓝[>] 0) (𝓝 (liminf g (𝓝[>] 0))) := by
  intro g
  apply slope_limit (K:=K)
  · filter_upwards [(nhdsGT_basis 0).mem_of_mem pa] with h hh
    have v := bound h ⟨hh.1.le,hh.2.le⟩
    exact ⟨div_nonneg v.1 hh.1.le,(div_le_iff₀ hh.1).mpr v.2⟩
  intro e pe
  filter_upwards [(nhdsGT_basis 0).mem_of_mem pa, fine _ (half_pos pe)] with s hs j
  have z : Tendsto (fun u : ℝ => K*u/s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero,zero_div] using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).const_mul K).div_const s
  filter_upwards [(nhdsGT_basis 0).mem_of_mem hs.1,z.eventually (gt_mem_nhds (half_pos pe))]
    with u hu h
  have k := j.bound hs.1 hu.1 hu.2.le (half_pos pe).le pk
    (fun r hr => bound r ⟨hr.1,hr.2.trans hs.2.le⟩)
  change K*u/s < e/2 at h
  unfold g
  linarith only [h,k]

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
