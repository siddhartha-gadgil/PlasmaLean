/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceCapSpan

/-! # A finite sum of delay thresholds converges to the censored delay -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

namespace Capped

variable {d x : ℝ}

def mesh (x d : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, if (j:ℝ) * (d/n) < x then d/n else 0

theorem formula (q : 0 < d) (h : x ≤ d) {n : ℕ} (p : 0 < n) :
    mesh x d n = ⌈x / (d/n)⌉₊ * (d/n) := by
  have w : 0 < d/n := by positivity
  have e : ⌈x / (d/n)⌉₊ ≤ n := Nat.ceil_le.mpr
    ((div_le_iff₀ w).mpr (h.trans_eq (by field_simp)))
  have b : (Finset.range n).filter (fun j : ℕ => (j:ℝ)*(d/n) < x) =
      Finset.range ⌈x / (d/n)⌉₊ := by
    ext j
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,← lt_div_iff₀ w,← Nat.lt_ceil]
    exact and_iff_right_of_imp fun k => lt_of_lt_of_le k e
  rw [mesh,← Finset.sum_filter,b,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem mesh_limit (q : 0 < d) (p : 0 ≤ x) (h : x ≤ d) :
    Tendsto (mesh x d) atTop (𝓝 x) := by
  have e : Tendsto (fun n : ℕ => d/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n : ℕ => x+d/n) atTop (𝓝 x) := by
    simpa using e.const_add x
  refine tendsto_const_nhds.squeeze' g ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [formula q h hn]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [formula q h hn]
  have k : 0 < d/n := by positivity
  have j := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg p k.le)) k
  rw [add_mul,one_mul,div_mul_cancel₀ _ k.ne'] at j
  exact j.le

end Capped

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
