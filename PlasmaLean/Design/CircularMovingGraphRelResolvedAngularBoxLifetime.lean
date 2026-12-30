/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedLifetime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxField

/-! # One first-stop bound for all rates in a prescribed box -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}
variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}

open Pulse.Retarded

theorem lifetime_box (b : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (ql : Q < L) (U : ℝ) (P : Parameters) (N e : ℝ) :
    ∃ B σ : ℝ, 0 ≤ B ∧ 0 < σ ∧ σ ≤ T ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3)
      (h : ∀ i, Measurable (rate i)), ∀ {w : ℝ} {pw : 0 < w} {pl : 0 < Λ} {P₀ R : ℝ} {s : Sensors}
        {f₀ : Total} {δ ε : ℝ} {k : MaxwellGroup.Kernel},
      k.UnitAt ε → 0 < δ →
      ∀ r : Run v pw pl e T pt.le P P₀ R N Q L s f₀ k h δ,
        σ ≤ r.time ∧ ∀ t ∈ Icc 0 r.time,
          size k r.pos.le (prefixHistory r.le r.u) C₀ t ≤ B := by
  obtain ⟨F,_,d⟩ := uniform_free v pt
  obtain ⟨B,pb,z⟩ := field_box masses_pos (charges e) U L (stopBudget P T N) C₀ T
    (P.loss+shift P) F
  refine ⟨B,min T ((L-Q)/(1+‖charges e‖*B)),pb,lt_min pt
    (div_pos (sub_pos.mpr ql) (by positivity)),min_le_left _ _,?_⟩
  filter_upwards [d] with Λ v₀ α ha rate law h w pw pl P₀ R s f₀ δ ε k unit pd r
  have f := v₀ pw pl k ε unit
  have j := z ha law h (r.caps b ql.le unit pd) r.prepared.2.2 unit
    (fun t ht => f t (Icc_subset_Icc_right r.le ht))
  exact ⟨stop_lower r.stop j,j⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
