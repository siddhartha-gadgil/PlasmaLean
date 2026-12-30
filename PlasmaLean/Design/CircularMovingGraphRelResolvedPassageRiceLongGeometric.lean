/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongGrowth

/-! # From a delay tail to a truncated mean -/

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

variable {V u : ℝ}

/-- A geometric subdivision avoids any measurability assumption on the
delay process as a function of the threshold. -/
theorem ClockData.root_cost (h : ClockData P A i) (b₀ : 0 < V)
    (b : ∀ r ∈ Ioc (0:ℝ) 1, Real.sqrt r * lag P A r ≤ V)
    (g : u ∈ Ioc (0:ℝ) 1) :
    spanCost P A u ≤ 4 * V * Real.sqrt u := by
  have step (n : ℕ) : ∀ r ∈ Ioc (0:ℝ) 1,
      Real.sqrt r * traffic P A ≤ 2^n * V →
      spanCost P A r ≤ 4 * V * Real.sqrt r := by
    induction n with
    | zero =>
      intro r p q
      rw [pow_zero,one_mul] at q
      calc
        _ ≤ r * traffic P A := h.cap_ceiling p.1
        _ = (Real.sqrt r * traffic P A) * Real.sqrt r := by
          rw [mul_right_comm,Real.mul_self_sqrt p.1.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    | succ n ih =>
      intro r p q
      rw [pow_succ] at q
      have s : r/4 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [p.1],by linarith [p.2]⟩
      have w : Real.sqrt (r/4) = Real.sqrt r/2 := by
        rw [Real.sqrt_div p.1.le,show Real.sqrt 4 = 2 by norm_num]

      have k := ih _ s (by rw [w,div_mul_eq_mul_div]; linarith)
      have e := b _ s
      rw [w] at k e
      have a : r * lag P A (r/4) ≤ 2 * V * Real.sqrt r := by
        calc
          _ = 2 * (Real.sqrt r/2 * lag P A (r/4)) * Real.sqrt r := by
            rw [show 2 * (Real.sqrt r/2 * lag P A (r/4)) * Real.sqrt r =
              (Real.sqrt r * Real.sqrt r) * lag P A (r/4) by ring,
              Real.mul_self_sqrt p.1.le]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      exact (h.growth s.1 (show r/4 < r by linarith [p.1])).trans (by linarith)
  obtain ⟨n,j⟩ := pow_unbounded_of_one_lt (Real.sqrt u * traffic P A/V) (by norm_num : (1:ℝ) < 2)
  exact step n u g ((div_lt_iff₀ b₀).mp j).le

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
