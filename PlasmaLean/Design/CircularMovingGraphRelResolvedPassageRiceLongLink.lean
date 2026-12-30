/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLongRoof

/-! # Selecting the two truncation horizons -/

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

variable {C H δ₀ δ B : ℝ}

/-- A sufficient separation of two time cutoffs. All these constants
are independent of the length, the angular rates and the histories. -/
structure SplitScale (H C δ₀ B δ : ℝ) : Prop where
  step : 1 < B
  absorbs : 4*C+2 ≤ H*B
  inside : B^2 * δ ≤ δ₀
  absorbs_last : B^2 * C * Real.sqrt δ ≤ 1
  small : δ ∈ Ioc (0:ℝ) 1

theorem split_scale (h : 0 < H) (c : 0 < C) (p : 0 < δ₀) :
    ∃ B δ, SplitScale H C δ₀ B δ := by
  let B := max 2 ((4*C+2)/H)
  have b : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have s : 0 < B := zero_lt_one.trans b
  let δ := min 1 (min (δ₀ / B^2) ((1/(B^2*C))^2))
  have f : δ ≤ min (δ₀ / B^2) ((1/(B^2*C))^2) := min_le_right _ _
  refine ⟨B,δ,b,?_,?_,?_,by unfold δ; exact ⟨by positivity,min_le_left _ _⟩⟩
  · rw [mul_comm H B]
    exact (div_le_iff₀ h).mp (le_max_right _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (f.trans (min_le_left _ _))
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,f.trans (min_le_right _ _)⟩


variable {a : ℝ}

/-- A measured lower bound for the capped mean on the window in which
the angular exposure is at least one. -/
def Occupied (P : Measure Kinetic.Book) (A : Set Space) (ℓ a H δ₀ : ℝ) : Prop :=
  ∀ u ∈ Ioc (0:ℝ) δ₀, 1 ≤ a*u →
    H * ℓ^2 * Real.sqrt u / Real.sqrt a ≤ spanCost P A u

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
