/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitFit

/-! # Common geometry and scale for both marked magnetic tori -/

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

abbrev firstMark (v : Device τ β) := range (Forms.torusMap v.pair.R v.pair.z)
abbrev secondMark (v : Device τ β) := range (Forms.torusMap v.pair.S v.pair.w)

structure PairFit (k m : Collar B) (v : Device τ β) (W : Set Space) (ε w Λ : ℝ)
    (i : Fin 4) (P s M₁ M₂ : ℝ) : Prop where
  first : Fit k v (firstMark v) W ε w Λ i P s M₁
  second : Fit m v (secondMark v) W ε w Λ i P s M₂

/-- Choose both collars before the phase profiles and launch scales.
Any length constant strictly larger than both leading Larmor sums
works at sufficiently large size. -/
theorem pair_fit (v : Device τ β) (p : 0 < ε) :
    ∃ k m : Collar (supportField v ε), ∃ η > (0:ℝ), ∃ M₁ > (0:ℝ), ∃ M₂ > (0:ℝ),
      ∀ W ⊆ thickening η (faces v), ∀ i : Fin 4, ∀ P : ℝ, 0 ≤ P →
      ∀ l > max (k.span i P) (m.span i P), ∀ w, ∀ᶠ Λ in atTop,
        PairFit k m v W ε w Λ i P (l/(SI.light*Λ)) M₁ M₂ := by
  obtain ⟨k,m,u,z,a,b⟩ := both_marks v p
  obtain ⟨r,t,M₁,p₁,e⟩ := (a.geometry u).fit
  obtain ⟨q,h,M₂,p₂,f⟩ := (b.geometry z).fit
  refine ⟨k,m,min r q,lt_min t h,M₁,p₁,M₂,p₂,?_⟩
  intro W s i P y l j w
  filter_upwards [e W (s.trans (thickening_mono (min_le_left _ _) _)) i P y l
      ((le_max_left _ _).trans_lt j) w,
    f W (s.trans (thickening_mono (min_le_right _ _) _)) i P y l
      ((le_max_right _ _).trans_lt j) w] with Λ x y
  exact ⟨x,y⟩

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
