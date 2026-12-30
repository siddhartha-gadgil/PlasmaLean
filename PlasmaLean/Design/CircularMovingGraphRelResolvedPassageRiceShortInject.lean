/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortPlateaux

/-! # An injective count of all witnessed short returns -/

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

namespace Detector
variable {B E : Set Space} {u : Jet Phase} {g : Phase → ℝ} {n j : ℕ}

theorem distinct (h : Good A i z) (p : CausalPath z) (d : 0 < Δ) :
    ∀ᶠ n in atTop, (seen A σ Δ g z).card ≤ count A Δ g n z := by
  let F n := drops (reading g z n) (near (band A Δ) z n) (10*(n+1))
  have a : ∀ᶠ n in atTop, ∀ t ∈ seen A σ Δ g z, ∃ l ∈ F n,
      t < Kinetic.instant (tick n l) ∧
      ∀ s ∈ hits A z, t < s → Kinetic.instant (tick n l) < s := by
    rw [Finset.eventually_all]
    intro t j
    obtain ⟨m,s,b,o,q,f,u⟩ := Finset.mem_filter.mp j
    have e := (h.mem_times.mp (quick_subset _ _ _ _ m)).1
    filter_upwards [record h p d e (h.mem_times.mp b).1 o q u] with n x
    obtain ⟨l,k,t,v⟩ := x
    exact ⟨l,k,t,fun y l m => v.trans_le (f y l m)⟩
  filter_upwards [a] with n e
  choose! j l b k using e
  have a (t) (m : t ∈ seen A σ Δ g z) : t ∈ hits A z :=
    (h.mem_times.mp (quick_subset _ _ _ _ (Finset.mem_filter.mp m).1)).1
  refine Finset.card_le_card_of_injOn j (fun t x => l _ x) ?_
  intro t w s r y
  rcases lt_trichotomy t s with u|u|u
  · have i := k _ w s (a s r) u
    rw [y] at i
    exact (i.not_ge (b s r).le).elim
  · exact u
  have i := k _ r t (a t w) u
  rw [← y] at i
  exact (i.not_ge (b t w).le).elim

theorem seen_budget (a : Cuts.Regular D) (p : Process D Y i P)
    (q : 0 < Δ) (h : u ∈ tests Y i) (j : admissible D Y i u)
    (t : ∀ᵐ z ∂P, Good A i z) (σ : ℝ) :
    ∃ H : Kinetic.Book → ℝ, Integrable H P ∧
      (∀ᵐ z ∂P, ((seen A σ Δ u.1 z).card : ℝ) ≤ H z) ∧
      (∫ z, H z ∂P) ≤ ∫ s, cost (wide A Δ) u.2.1 s ∂Kinetic.occupied D Y i 0 10 := by
  obtain ⟨H,m,l,b⟩ := expected a p A q h j
  refine ⟨H,m,?_,b⟩
  filter_upwards [t,causal p,l] with z x c e
  exact e _ (distinct x c q)

end Detector
end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
