/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullSource

/-! # Local uniform convergence beyond the initial angular boundary layer -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀) (p : b.Q ≤ L)
variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem stage_atTime (α : Fin 6 → ℝ) (h : ∀ i, 0 ≤ α i) {y : ℝ} (q : 0 < y) (s : ℝ) :
    stage (Spectrum.atTime α y⁻¹) s = realTime α (s/y) := by
  funext i
  simp only [stage,realTime,Spectrum.atTime,Spectrum.finite,
    max_eq_right (mul_nonneg (h i) (inv_pos.mpr q).le),Set.notMem_empty,ite_false]
  congr 1
  ring

include p in
theorem force_limit (h : Track a y α) {φ : ℕ → ℕ} (u : Tendsto φ atTop atTop)
    {g : ℕ → ℝ} (v : Tendsto g atTop (𝓝 s)) (hs : 0 < s) :
    Tendsto (fun n => force r₀ (realTime (α (φ n)) (g n/y (φ n)))) atTop
      (𝓝 (driver r₀ a s)) := by
  refine (force_cont r₀ p).continuousAt.tendsto.comp
    (show Tendsto (fun n => realTime (α (φ n)) (g n/y (φ n))) atTop (𝓝 (stage a s)) from ?_)
  rw [tendsto_pi_nhds]
  intro i
  have eq : (fun n => realTime (α (φ n)) (g n/y (φ n)) i) =
      fun n => ENNReal.ofReal (α (φ n) i/y (φ n)*g n) := by
    funext n
    unfold realTime
    congr 1
    ring
  rw [eq,stage]
  split
  · rename_i j
    apply ENNReal.tendsto_ofReal_nhds_top.mpr
    refine tendsto_atTop_mono' _ ?_ (((h.diverge _ j).comp u).atTop_mul_const (half_pos hs))
    filter_upwards [v.eventually (lt_mem_nhds (half_lt_self hs))] with n k
    exact mul_le_mul_of_nonneg_left k.le (div_nonneg (h.pos _ _) (h.py _).le)
  rename_i j
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((h.finite i j).comp u).mul v)

include p in
theorem force_uniform (h : Track a y α) (u : 0 < η) {σ : ℝ} (q : 0 < σ) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc σ T,
      dist (force r₀ (realTime (α n) (s/y n))) (driver r₀ a s) ≤ η := by
  by_contra b
  have j := frequently_atTop.mp (not_eventually.mp b)
  push Not at j
  choose φ hφ g hg k using j
  obtain ⟨s,i,ψ,w,l⟩ := isCompact_Icc.tendsto_subseq hg
  have v := tendsto_atTop_mono hφ tendsto_id
  have d := (force_limit r₀ p h (v.comp w.tendsto_atTop) l (q.trans_le i.1)).dist
    ((driver_cont r₀ p a).continuousAt.tendsto.comp l)
  rw [dist_self] at d
  obtain ⟨n,o⟩ := (d.eventually (gt_mem_nhds u)).exists
  exact (k (ψ n)).not_ge o.le

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
