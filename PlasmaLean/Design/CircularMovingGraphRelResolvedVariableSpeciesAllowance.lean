/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableAllowance

/-! # Causal or rapid bound for each individual species -/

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


theorem species_allowance (g : Radials b y L hi) (pe : 0 < ε)
    (p : 0 ≤ L) (pw : 0 < w) (i : Fin 4) (j : PulseSpecies) :
    ∃ X > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Fin 4 → Measure Book} {K C : ℝ},
      (∀ m, 0 ≤ α m) → Measured r y K C → ObservationDomain v W w Λ A D →
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      (R i).real (reaching (faces v) (SI.light*Λ)) ≤
        allowance X (SI.light*Λ) (α i.castSucc.castSucc) * resident v R (SI.light*Λ) j := by
  obtain ⟨Z,hZ,h⟩ := all_causal (y:=y) b L
  obtain ⟨P,Q,_,q,k⟩ := Rapid.pressure_faces g pe p i j pw
  let a := Gross.initial (seedCell v) j
  refine ⟨max Z ((P+Q)/a),hZ.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,k] with Λ u z W S A D α d r R K C ha m obs law
  have t := u m obs law
  have l := mul_pos light_pos d.length
  have y := t.positive j
  rcases le_total (α i.castSucc.castSucc) 1 with e|e
  · rw [allowance,max_eq_left e,Real.sqrt_one,div_one]
    exact ((single_le_faceCount v R _ i).trans (t.controls j)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) l.le) y.le)
  have f := (z ha e m obs (law i) (law (position j))).trans
    (to_allowance q e l (Gross.initial_pos (cell_volume v) j))
  exact (div_le_iff₀ y).mp (f.trans (allowance_mono l (le_max_right _ _) _))

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
