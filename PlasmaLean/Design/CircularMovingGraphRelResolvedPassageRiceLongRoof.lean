/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongRecover

/-! # Tail bounds across both exposure regimes -/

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

variable {C a u : ℝ}

/-- The total number of passages costs at most area; the tail costs
at most area divided by the square root of the exposure. -/
structure Roof (P : Measure Kinetic.Book) (A : Set Space) (ℓ a C : ℝ) : Prop where
  total : traffic P A ≤ C * ℓ^2
  high : ∀ r ∈ Ioc (0:ℝ) 1, 1 ≤ a*r → lag P A r ≤ C * ℓ^2 / Real.sqrt (a*r)

theorem Roof.upper (s : Roof P A ℓ a C) (h : ClockData P A i) (p : u ∈ Ioc (0:ℝ) 1) :
    lag P A u ≤ C * ℓ^2 / Real.sqrt (max 1 (a*u)) := by
  rcases le_total 1 (a*u) with j|j
  · rw [max_eq_right j]
    exact s.high u p j
  rw [max_eq_left j,Real.sqrt_one,div_one]
  exact (h.lag_ceiling u).trans s.total

theorem Roof.scaled (s : Roof P A ℓ a C) (h : ClockData P A i)
    (pa : 0 < a) (pc : 0 < C) :
    ∀ r ∈ Ioc (0:ℝ) 1, Real.sqrt r * lag P A r ≤ C * (ℓ^2 / Real.sqrt a) := by
  intro r p
  have g := p.1
  have m := s.upper h p
  have k : lag P A r ≤ C * ℓ^2 / Real.sqrt (a*r) :=
    m.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (le_max_right _ _)))
  rw [Real.sqrt_mul pa.le,div_mul_eq_div_div] at k
  rw [← mul_div_assoc,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp k

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
