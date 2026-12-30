/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateWindow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortMeasurable

/-! # Combining the measurable short and long delay estimates -/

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

variable {d₀ η N : ℝ}

theorem interval (m : MeasurableSet A) (g : ∀ᵐ z ∂P, Good A i z)
    (p : 0 < d₀) (q : d₀ < Δ) (s : |σ| = 1)
    (pn : 0 < N)
    (total : Integrable (count (times A σ)) P ∧ (∫ z, count (times A σ) z ∂P) = N)
    {H K : Kinetic.Book → ℝ} (a : Integrable H P)
    (b : ∀ᵐ z ∂P, ((quick A σ d₀ z).card : ℝ) ≤ H z) (h : (∫ z, H z ∂P) ≤ η/2*N)
    (u : Integrable K P) (l : ∀ᵐ z ∂P, ((late A σ Δ z).card : ℝ) ≤ K z)
    (k : (∫ z, K z ∂P) ≤ η/2*N) :
    ReturnWindow P A i σ d₀ Δ η N := by
  have e := integrable_quick m g s a b
  have j : Integrable (count (quick A σ Δ)) P :=
    integrable_quick m g s total.1 (ae_of_all _ fun _ =>
      Nat.cast_le.mpr (Finset.card_le_card (quick_subset _ _ _ _)))
  have c : count (late A σ Δ) = fun z => count (times A σ) z - count (quick A σ Δ) z := by
    funext z
    simp only [count,late,Finset.card_sdiff_of_subset (quick_subset _ _ _ _),
      Nat.cast_sub (Finset.card_le_card (quick_subset _ _ _ _))]
  have v : Integrable (count (late A σ Δ)) P := c.symm ▸ total.1.sub j
  exact return_window pn p q g total.1 total.2 e ((integral_mono_ae e a b).trans h) j
    ((integral_mono_ae v u l).trans k)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
