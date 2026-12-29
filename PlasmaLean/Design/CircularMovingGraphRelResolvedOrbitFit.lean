/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitFraction
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitBothMarks

/-! # Scale selection before the history law and the choice of realization -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {j : PulseSpecies} {l M₀ : ℝ}

theorem Follows.geometry (g : Follows k (core v.v.R v.v.z) U)
    (e : Identifies k v ε) : Geometry k v ε U :=
  ⟨e,g.compact,g.inside,g.cover,g.strips⟩

/-- Geometry and orbit thresholds for a single protected magnetic surface.
The full width s is dimensionless in the defining coordinate. -/
structure Fit (k : Collar B) (v : Device τ β) (U W : Set Space) (ε w Λ : ℝ)
    (i : Fin 4) (P s M₀ : ℝ) : Prop where
  spec : Geometry k v ε U
  safe : expand Λ k.Ω ⊆ shieldInner v W w Λ
  width : k.window (SI.light*Λ) i P ≤ s
  positive : 0 < s
  small : s < k.δ
  price : 0 < M₀
  thin : volume.real (k.strip s) ≤ M₀*s

theorem Geometry.fit (g : Geometry k v ε U) :
    ∃ η > (0:ℝ), ∃ M₀ > (0:ℝ), ∀ W ⊆ thickening η (faces v), ∀ (i : Fin 4)
      (P : ℝ), 0 ≤ P → ∀ l > k.span i P, ∀ w, ∀ᶠ Λ in atTop,
        Fit k v U W ε w Λ i P (l / (SI.light*Λ)) M₀ := by
  obtain ⟨η,p,s⟩ := g.shield
  obtain ⟨m,b,a⟩ := g.thin
  refine ⟨η,p,m,b,?_⟩
  intro W h i P u l t w
  filter_upwards [s W h w,k.asymptotic i t,eventually_gt_atTop (0:ℝ)] with Λ z q hΛ
  have r := div_pos ((k.span_nonneg i u).trans_lt t) (mul_pos light_pos hΛ)
  exact ⟨g,z,q.1,r,q.2.1,b,a _ ⟨r,q.2.2⟩⟩

variable {s : ℝ}

theorem Fit.access (f : Fit k v U W ε w Λ (position j) P s M₀)
    (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (law : Controlled D r.system (position j) R)
    (a : α (position j).castSucc.castSucc = 0)
    (m : Radius x (position j) P) :
    Access k U (SI.light*Λ) j s M₀ R :=
  Orbit.access h f.spec f.safe obs law a m f.width f.positive.le f.small f.thin

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
