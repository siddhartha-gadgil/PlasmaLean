/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankLaw

/-! # From the directional occupation bounds to a common return law -/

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

variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space}

theorem ClockData.directed (h : ClockData P A i)
    (l : 0 < ℓ) (j : 0 < C) (k : SplitScale H C δ₀ B δ)
    (f : Roof P A ℓ a C) (r : ∀ σ, |σ| = 1 → DirOccupied P A σ ℓ a H δ₀)
    (e : Edge A U ℓ) (p : Kinetic.Process D Y i P) (c : IsClosed U)
    (t : traffic P A = 2*Z₀*ℓ^2) (o : ∀ σ, |σ| = 1 → dirTraffic P A σ = Z₀*ℓ^2) :
    Directed P A U i ℓ a B C δ Z₀ := by
  have g : Occupied P A ℓ a H δ₀ :=
    fun _ q u => (r _ abs_one _ q u).trans (h.dir_total_le abs_one q.1)
  have y := h.returns l j k f g e p c t
  have z : spanCost P A 10 ≤ 20*lag P A 10 := by
    rw [y.final_count]
    exact (h.integral p e (visitors_meas p c l)).2
  have b : ∀ σ, |σ| = 1 → 1 ≤ a*δ → ∀ u ∈ Ioc (0:ℝ) δ, DirBand P A σ ℓ a B C u :=
    fun _ s w _ v => k.dir_band h f s (r _ s) l j v w
  exact ⟨y,o,fun _ s u => h.dir_bill s (zero_lt_one.trans k.step) f k.small u (b _ s u) z,b⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
