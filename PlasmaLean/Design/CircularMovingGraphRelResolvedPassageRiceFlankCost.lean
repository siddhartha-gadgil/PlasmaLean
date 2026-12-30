/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankDelay

/-! # Measurability and integrability of a single-sign capped delay sum -/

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

variable {d : ℝ}

def dirMesh (A : Set Space) (σ d : ℝ) (n : ℕ) (z : Kinetic.Book) :=
  ∑ j ∈ Finset.range n, count (late A σ (j * (d/n))) z * (d/n)

theorem Good.dir_limit (h : Good A i z) (q : 0 < d) (σ : ℝ) :
    Tendsto (fun n => dirMesh A σ d n z) atTop (𝓝 (dirCost A σ d z)) := by
  have m (n : ℕ) : dirMesh A σ d n z = ∑ t ∈ times A σ z,
      Capped.mesh (Capped.delay (allTimes A z) d t) d n := by
    simp only [dirMesh,Capped.mesh]
    rw [Finset.sum_comm (s:=times A σ z)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have a := Finset.mem_range.mp hj
    have r : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a
    have e : j * (d/n) < d := by
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm d]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast a) q
    rw [count,← h.delay_filter e σ,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp_rw [m,dirCost]
  exact tendsto_finsetSum _ fun _ _ => Capped.mesh_limit q
    (Capped.delay_pos q).le Capped.delay_le

theorem ClockData.dirCost (h : ClockData P A i) (s : |σ| = 1) (p : 0 < d) :
    Integrable (dirCost A σ d) P := by
  have m (n : ℕ) : Integrable (dirMesh A σ d n) P :=
    integrable_finsetSum _ fun _ _ => (h.late s _).mul_const _
  have g : AEStronglyMeasurable (Encounter.dirCost A σ d) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (m n).aestronglyMeasurable)
      (h.good.mono fun _ v => v.dir_limit p σ)
  apply Integrable.mono' ((h.finite σ s).mul_const d) g
  filter_upwards with z
  have q : 0 ≤ Encounter.dirCost A σ d z :=
    Finset.sum_nonneg fun _ _ => (Capped.delay_pos p).le
  rw [Real.norm_of_nonneg q,Encounter.dirCost]
  refine (Finset.sum_le_sum (g:=fun _ => d) (fun _ _ => Capped.delay_le)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_rfl

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
