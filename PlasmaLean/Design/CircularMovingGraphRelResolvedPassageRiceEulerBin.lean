/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerFinite

/-! # Each encounter lies strictly between two consecutive mesh points -/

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
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

def bin (n : ℕ) (t : ℝ) := ⌈t*((n:ℝ)+1)⌉₊ - 1

def after (n : ℕ) (t : ℝ) := Kinetic.instant (tick n (bin n t + 1))

theorem bin_correct {n j : ℕ} (h : j < 10*(n+1))
    (k : t ∈ Ioc (Kinetic.instant (tick n j)) (Kinetic.instant (tick n (j+1)))) :
    bin n t = j := by
  rw [tick_time h.le,tick_time h] at k
  have e : ⌈t * ((n:ℝ)+1)⌉₊ = j+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one]
    refine ⟨(div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.1,?_⟩
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp k.2
  rw [bin,e,Nat.add_sub_cancel]

theorem Good.bin_lt (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) (n : ℕ) :
    bin n t < 10*(n+1) := by
  have l : 0 < t := (h.interior t e).1.1
  have p : 0 < ⌈t*((n:ℝ)+1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have u : ⌈t*((n:ℝ)+1)⌉₊ ≤ 10*(n+1) := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right e.1.2 (by positivity)
  unfold bin
  omega

theorem Good.between (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) (n : ℕ) :
    prior n t < t ∧ t < after n t := by
  have l : 0 < t := (h.interior t e).1.1
  have p : 0 < ⌈t*((n:ℝ)+1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have j := h.bin_lt e n
  refine ⟨?_,lt_of_le_of_ne ?_ ?_⟩
  · change Kinetic.instant (tick n (bin n t)) < t
    rw [tick_time j.le,div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1),bin]
    exact ((Nat.ceil_eq_iff p.ne').mp rfl).1
  · erw [after,tick_time j,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1),
      bin,show (⌈t*((n:ℝ)+1)⌉₊-1).succ = ⌈t*((n:ℝ)+1)⌉₊ by omega]
    exact Nat.le_ceil _
  intro r
  exact h.off _ (r ▸ (show particlePosition z t ∈ frontier A from e.2))

theorem Good.after_limit (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) :
    Tendsto (fun n => after n t) atTop (𝓝[I] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (tick n _).property⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h.between e n).2.le)]
  exact (sub_le_sub_left (h.between e n).1.le _).trans_eq (tick_step (h.bin_lt e n)).2

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
