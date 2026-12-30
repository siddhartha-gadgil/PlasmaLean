/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCausalFaces

/-! # Uniform pressure contact cap for the same pulse and path laws -/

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

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}


/-- A single length and a single contact constant work for all admissible
widths, scattering strengths, and realizations of the four kinetic laws
at the indicated momentum bound. -/
theorem all_causal (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    ∃ XF > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S w F A D}
      {hi : Rel.Collision.A+7000 ≤ F} {α : Fin 6 → ℝ}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Fin 4 → Measure Book} {K C : ℝ},
      Measured r y K C → ObservationDomain v W w Λ A D →
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      Summary v R (SI.light*Λ) (XF / (SI.light*Λ)) := by
  obtain ⟨H,_,h⟩ := causal_faces b L
  have : Finite PulseSpecies := Finite.of_injective position (by
    intro i j e
    cases i <;> cases j <;> first | rfl | contradiction)
  obtain ⟨X,hx⟩ := (Set.finite_range (fun j => H / Gross.initial (seedCell v) j)).bddAbove
  refine ⟨max 1 X,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h] with Λ t W S w F A D hi α d r R K C m obs law
  have sh := cell_quiet m.preserved.clear
  have l := mul_pos light_pos d.length
  refine ⟨fun j => resident_positive m.preserved obs (law (position j)) (cell_meas v)
    (cell_volume v) sh,?_⟩
  intro j
  have q : H / Gross.initial (seedCell v) j ≤ X := hx (mem_range_self j)
  have s := (div_le_iff₀ (Gross.initial_pos (cell_volume v) j)).mp
    (q.trans (le_max_right 1 X))
  rw [resident,resident_mass m.preserved obs (law (position j)) (cell_meas v)
    (cell_volume v) sh]
  exact (t r obs.regular law).trans
    ((mul_le_mul_of_nonneg_left s (sq_nonneg (SI.light*Λ))).trans_eq (by field_simp))

theorem all_strengths (_g : Radials b y L hi) (_pe : 0 < ε) (_p : 0 ≤ L) (_pw : 0 < w) :
    ∃ XF > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Fin 4 → Measure Book} {K C : ℝ},
      (∀ m, 0 ≤ α m) → Measured r y K C → ObservationDomain v W w Λ A D →
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      Summary v R (SI.light*Λ) (XF / (SI.light*Λ)) := by
  obtain ⟨X,q,h⟩ := all_causal (y:=y) b L
  refine ⟨X,q,?_⟩
  filter_upwards [h] with Λ h W S A D α d r R K C _ m obs law
  exact h m obs law

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
