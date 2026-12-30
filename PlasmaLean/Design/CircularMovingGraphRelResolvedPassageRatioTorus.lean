/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioReading
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossArea

/-! # Fraction of one-way flux per visitor at a marked torus -/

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

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic.Passage

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}

variable {X : Gross.Angle → Space} {c₁ c₂ frac joules : ℝ}

/-- The scale-independent factor is a geometric area and the same
integrated SI speed moment for either orientation. -/
theorem reference_area (x : Zone v.a c 1) (j : PulseSpecies) (H : Set Space)
    (s : ContDiff ℝ 2 X) : referenceRatio x X H j =
    Gross.area X * IsotropicFlux.pulse x (position j) (fun _ => 1) I /
      (4 * Gross.initial H j) := by
  rw [referenceRatio,IsotropicFlux.area x _ continuous_const (fun _ _ => rfl)
    s measurableSet_Icc Subset.rfl]
  ring

/-- The rate dependence of the quotient on one fixed surface.
Both constants are fixed before the physical length and all six rates. -/
theorem torus_ratio {Y Z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus Y Z)
    (vol : 0 < volume.real (core Y Z)) (x : Zone v.a c 1) (j : PulseSpecies)
    (p : 0 < c₁) (q : 0 < c₂) :
    let X := torusMap Y Z
    let H := core Y Z
    let P := referenceRatio x X H j
    0 < P/c₂ ∧ 0 < P/c₁ ∧
    ∀ {y : Zone v.a c 0.9} {b : Family J x (Spatial.chargeUnit ε) M 10}
      {Λ : ℝ} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Measure Book} {K C : ℝ} {A D : Set Space}
      {frac joules : ℝ},
      Measured r y K C → ObservationDomain v W w Λ A D →
      Gross.Tree.Kinetic.Process D r.system (position j) R →
      expand Λ H ⊆ shieldInner v W w Λ → r.Crossings X H frac joules →
      let ℓ := SI.light*Λ
      Floor R (range X) H ℓ (c₁/Rapid.scale j α ℓ) →
      AllContacts R (range X) H ℓ (c₂/Rapid.scale j α ℓ) →
      let N := R.real (reaching (range X) ℓ)
      let a := Real.sqrt (max 1 (α (position j).castSucc.castSucc))
      0 < N ∧ ∀ σ : ℝ, |σ| = 1 →
        r.count (ℓ • X) j σ I / N ∈ Icc (P/c₂*a) (P/c₁*a) := by
  have pos : 0 < referenceRatio x (torusMap Y Z) (core Y Z) j :=
    div_pos (half_pos (Gross.positive_amount x emb j)) (Gross.initial_pos vol j)
  refine ⟨div_pos pos q,div_pos pos p,?_⟩
  intro y b Λ α d r R K C A D frac joules h o g sh cr ℓ lo up
  have me : MeasurableSet (core Y Z) :=
    (emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
      _).measurableSet
  obtain ⟨m,_,_,u⟩ := ratio h o g me vol sh cr p q lo up
  exact ⟨m,u⟩

end Magnetic.Passage

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
