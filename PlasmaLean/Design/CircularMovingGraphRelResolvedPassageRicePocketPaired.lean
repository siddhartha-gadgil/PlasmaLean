/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRicePocketLower

/-! # Uniform capped return length on both tori for the four thermal laws -/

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

variable {U : Set Space}

variable {s δ : ℝ}

def CostAt (b : Family J x (Spatial.chargeUnit ε) M 10) (W A : Set Space)
    (w Λ H δ : ℝ) : Prop :=
  ∀ {L F K C : ℝ} {D₀ D : Set Space} {S : ℝ → Ray.MatrixField}
    {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
    {r : Measurement d} {Q : Fin 4 → Measure Kinetic.Book},
    Measured r y K C → ObservationDomain v W w Λ D₀ D →
    (∀ i, Kinetic.Dynamics D r.system i (Q i)) → (∀ i, 0 ≤ α i) →
    ∀ i : Fin 4, ∀ Δ ∈ Ioc (0:ℝ) δ, 1 ≤ α i.castSucc.castSucc * Δ →
      H * (SI.light*Λ)^2 * Real.sqrt Δ / Real.sqrt (α i.castSucc.castSucc) ≤
        ∫ z, cost (Gross.region A (SI.light*Λ)) Δ z ∂Q i

structure BothCost (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space)
    (w Λ H δ : ℝ) : Prop where
  inner : CostAt b W (PhaseData.core v.pair.R v.pair.z) w Λ H δ
  outer : CostAt b W (PhaseData.core v.pair.S v.pair.w) w Λ H δ

/-- The cap can vary after the angular strengths and the laws are chosen. -/
theorem paired_cost (v : Device τ β) :
    ∃ δ₀ > (0:ℝ), ∀ W ⊆ thickening δ₀ (faces v), ∀ ε > (0:ℝ),
    ∀ {c M : ℝ} {x : Zone v.a c 1} {u : Traces v} {J : Gaps u},
    ∀ b : Family J x (Spatial.chargeUnit ε) M 10,
    ∃ H > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∀ w : ℝ, ∀ᶠ Λ in atTop, BothCost b W w Λ H δ := by
  obtain ⟨δ₀,p,m⟩ := IntervalTest.paired_bins v
  refine ⟨δ₀,p,?_⟩
  intro W h ε e c M x u J b
  obtain ⟨H,g,δ,t,f⟩ := m W h ε e b
  have a : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! u
    simp [u] at k
  refine ⟨δ/3*H,mul_pos (div_pos t.1 (by norm_num)) g,δ,t,?_⟩
  intro w
  filter_upwards [f w] with Λ r₀
  constructor
  · intro L F K C D₀ D S y hi α d r Q h obs laws k i Δ q j
    have l := (device r h.preserved obs laws).1
    have edge := mark_edge v.pair.one.emb (a.subset v.pair.strict.subset).isCompact_closure
      n (mul_pos light_pos d.length)
    exact l.scaled_cost edge (laws i).toProcess t.1 q.1 g _
      (fun s hs => r₀.inner h obs laws k i s hs Δ q j)
  intro L F K C D₀ D S y hi α d r Q h obs laws k i Δ q j
  have l := (device r h.preserved obs laws).2
  have edge := mark_edge v.pair.two.emb a.isCompact_closure
    (n.mono v.pair.strict.subset) (mul_pos light_pos d.length)
  exact l.scaled_cost edge (laws i).toProcess t.1 q.1 g _
    (fun s hs => r₀.outer h obs laws k i s hs Δ q j)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
