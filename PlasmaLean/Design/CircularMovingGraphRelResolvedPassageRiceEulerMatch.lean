/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerBin

/-! # Eventual agreement between a signed mesh edge and its crossing -/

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

theorem Good.inject (h : Good A i z) :
    ∀ᶠ n in atTop, Set.InjOn (bin n) (hits A z) := by
  suffices v : ∀ᶠ n in atTop, ∀ t ∈ hits A z, ∀ s ∈ hits A z, bin n t = bin n s → t = s from
    v.mono fun _ k _ t _ s => k _ t _ s
  rw [h.finite.eventually_all]
  intro t a
  rw [h.finite.eventually_all]
  intro s b
  have l := (tendsto_nhdsWithin_iff.mp (prior_limit a.1)).1
  have r := (tendsto_nhdsWithin_iff.mp (prior_limit b.1)).1
  have k (n : ℕ) (j : bin n t = bin n s) : prior n t = prior n s :=
    congrArg (fun k => Kinetic.instant (tick n k)) j
  rcases lt_trichotomy t s with j|j|j
  · filter_upwards [l.eventually_lt r j] with n m u
    exact (m.ne (k n u)).elim
  · exact Eventually.of_forall fun _ _ => j
  filter_upwards [r.eventually_lt l j] with n m u
  exact (m.ne' (k n u)).elim

theorem Good.recognize (h : Good A i z) {t : ℝ} (e : t ∈ hits A z) :
    ∀ᶠ n in atTop, side A z (prior n t) - side A z (after n t) = orientation A z t := by
  have l := (tendsto_nhdsWithin_iff.mp (prior_limit e.1)).1
  have r := (tendsto_nhdsWithin_iff.mp (h.after_limit e)).1
  filter_upwards [l.eventually (h.endpoints e),r.eventually (h.endpoints e)] with n p q
  rw [p.1 (h.between e n).1,q.2 (h.between e n).2]
  ring

theorem Good.recognize_all (h : Good A i z) (σ : ℝ) (s : |σ| = 1) :
    ∀ᶠ n in atTop, ∀ t ∈ hits A z, Tally.mass σ (side A z) n (bin n t) =
      if orientation A z t = σ then 1 else 0 := by
  rw [h.finite.eventually_all]
  intro t e
  filter_upwards [h.recognize e] with n v
  change max (σ * (side A z (prior n t) - side A z (after n t))) 0 = _
  rw [v]
  rcases (abs_eq zero_le_one).mp s with rfl|rfl <;>
    rcases h.outside e with ⟨i,_⟩|⟨i,_⟩ <;> norm_num [i]

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
