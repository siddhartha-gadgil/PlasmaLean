/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowBound
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageCriterion

/-! # The short-window correction on every measured thermal track -/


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

variable {B : Space → Space} {k : Collar B} {U V : Set Space} {r₀ : Patch k U}
    {t : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {N : ℝ}

variable {P : Measure Book} {K C E Y : ℝ} {r : Measurement d}
open Gross.Tree Gross.Transition
namespace IntervalTest
variable {Δ δ s : ℝ}
theorem bounded (r₀ : Patch k U) (ck : Smooth k) (f : Geometry k v ε U)
    (x : Zone v.a c 1) (i : Fin 4) :
    ∃ G > (0:ℝ), ∀ {w Λ L F M : ℝ} {W A D : Set Space}
      {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
      {y : Zone v.a c 0.9} {hi : Rel.Collision.A+7000 ≤ F}
      {b : Family J x (Spatial.chargeUnit ε) M 10} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {C K : ℝ} {P : Measure Book},
      Measured r y K C → ObservationDomain v W w Λ A D →
      expand Λ k.Ω ⊆ shieldInner v W w Λ → Process D r.system i P →
      1 ≤ SI.light*Λ → ∀ Δ, Scale (α i.castSucc.castSucc) Δ →
      ∀ᵐ z ∂P, Throughout z (fun a =>
        |(signal r₀ r.system i (SI.light*Λ) (α i.castSucc.castSucc) Δ).1 a| ≤ G ∧
        |(signal r₀ r.system i (SI.light*Λ) (α i.castSucc.castSucc) Δ).2.1 a| ≤ G / Δ) := by
  obtain ⟨V,p,a⟩ := radius_exists x i
  obtain ⟨G,q,w⟩ := signal_bound r₀ ck f.compact i p.le
  refine ⟨G,q,?_⟩
  intro w₀ Λ L F M W A D S u J y hi b α d r C K P h obs o e l Δ j
  have m := w r.system l (aligned h f.identifies o) _ Δ j (fun s => by rw [frequency,r.rate_eq])
  have n := Occupation.Variable.occupied_paths obs.regular e (closed_zone k _ _)
    (occupied_cap h.preserved o a obs.regular)
  filter_upwards [short e (one_pos.trans_le l),n] with z s g
  exact s.throughout (fun _ t => m _ (g t))

end IntervalTest
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
