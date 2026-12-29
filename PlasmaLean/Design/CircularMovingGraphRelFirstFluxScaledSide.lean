/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxRadialDerivative
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteMeasure

/-! # Dilation preserves the one-sided chart property -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
variable {k : ℝ}

theorem scaled_ray (p : 0 < k) (v : Space) :
    Tendsto (fun z : ℝ × Space => (z.1/k,z.2)) (Prompt.cone v) (Prompt.cone v) := by
  have y : Tendsto (fun t : ℝ => t/k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have j : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_div] using j.div_const k
    filter_upwards [self_mem_nhdsWithin] with t h
    exact div_pos h p
  exact (y.comp tendsto_fst).prodMk tendsto_snd

theorem scaled_offset (p : 0 < k) (x v : Space) (t : ℝ) :
    Dilation.back k (k • x + t • v) = x + (t/k) • v := by
  rw [Dilation.back,smul_add,inv_smul_smul₀ p.ne',smul_smul,div_eq_inv_mul]

theorem Surface.scaled_side (b : Surface D) (p : 0 < k)
    (q : Plane) (v : Space) (h : 0 < ⟪b.n q,v⟫) :
    (∀ᶠ z in Prompt.cone v, k • b.F q + z.1 • z.2 ∈ region k D) ∧
    ∀ᶠ z in Prompt.cone (-v), k • b.F q + z.1 • z.2 ∉ closure (region k D) := by
  obtain ⟨j,l⟩ := b.side q v h
  constructor
  · filter_upwards [(scaled_ray p v).eventually j] with z hz
    change Dilation.back k _ ∈ D
    rwa [scaled_offset p]
  filter_upwards [(scaled_ray p (-v)).eventually l] with z hz
  change _ ∉ closure (Dilation.back k ⁻¹' D)
  rwa [Cuts.closure_scale p,mem_preimage,scaled_offset p]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
