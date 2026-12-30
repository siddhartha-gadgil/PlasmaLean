/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidValid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRatioBounds
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDenominator
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossBoth

/-! # Absolute passage per distinct visitor -/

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

/-- One-direction phase amount at reference size divided by launch
stock. This scale contains neither the length nor the angular rates. -/
def referenceRatio (x : Zone v.a c 1) (X : Gross.Angle → Space) (H : Set Space)
    (j : PulseSpecies) :=
  Gross.amount x X (position j) (fun _ => 1) I / 2 / Gross.initial H j

/-- The numerator is one-way Eulerian flux and the denominator the
measure of paths reaching the chart. No identification with the
expected number of pathwise crossings is assumed. -/
theorem ratio (h : Measured r y K C) (obs : ObservationDomain v W w Λ A D)
    (g : Gross.Tree.Kinetic.Process D r.system (position j) R)
    (me : MeasurableSet H) (vol : 0 < volume.real H)
    (sh : expand Λ H ⊆ shieldInner v W w Λ)
    (cr : r.Crossings X H frac joules) (p : 0 < c₁) (q : 0 < c₂)
    (lo : Floor R (range X) H (SI.light*Λ) (c₁/Rapid.scale j α (SI.light*Λ)))
    (hi : AllContacts R (range X) H (SI.light*Λ) (c₂/Rapid.scale j α (SI.light*Λ))) :
    let ℓ := SI.light*Λ
    let N := R.real (reaching (range X) ℓ)
    let Z := referenceRatio x X H j
    let a := Real.sqrt (max 1 (α (position j).castSucc.castSucc))
    0 < N ∧ 0 < Z/c₂ ∧ 0 < Z/c₁ ∧
      ∀ σ : ℝ, |σ| = 1 →
        r.count (ℓ • X) j σ I / N ∈ Icc (Z/c₂*a) (Z/c₁*a) := by
  have e := mul_pos light_pos d.length
  have n := Gross.initial_pos vol j
  have a : 0 < Real.sqrt (max 1 (α (position j).castSucc.castSucc)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left ..))
  have z := resident_mass h.preserved obs g me vol sh
  obtain ⟨m,i⟩ := visitor_bounds e a n p q z lo hi
  have t := (cr.positive 1 abs_one).1 j
  rw [(cr.directions 1 abs_one I Subset.rfl measurableSet_Icc).1 j] at t
  rw [lt_div_iff₀ (by norm_num),zero_mul] at t
  have b := pos_of_mul_pos_right t (sq_nonneg _)
  dsimp only [referenceRatio]
  refine ⟨m,by positivity,by positivity,?_⟩
  intro σ s
  rw [(cr.directions σ s I Subset.rfl measurableSet_Icc).1 j]
  exact compare_ratio e a n p q m b i

end Magnetic.Passage

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
