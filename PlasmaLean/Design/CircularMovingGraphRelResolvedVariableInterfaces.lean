/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableThreshold

/-! # Simultaneous pressure-interface cap for all four charged kinetic laws -/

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

def resident (v : Device τ β) (R : Fin 4 → Measure Book) (ℓ : ℝ) (j : PulseSpecies) :=
  (R (position j)).real (Crossing.residents (Gross.region (seedCell v) ℓ) 0)

def faceCount (v : Device τ β) (R : Fin 4 → Measure Book) (ℓ : ℝ) :=
  ∑ i, (R i).real (reaching (faces v) ℓ)

/-- Count each trajectory once even if it visits both pressure faces.
The sum includes helium, whose own initial population vanishes. Each
nonzero thermal inventory provides a valid denominator. -/
structure Summary (v : Device τ β) (R : Fin 4 → Measure Book) (ℓ f : ℝ) : Prop where
  positive : ∀ j, 0 < resident v R ℓ j
  controls : ∀ j, faceCount v R ℓ ≤ f * resident v R ℓ j

theorem both (g : Radials b y L hi) (pe : 0 < ε) (K : ℝ) (p : 0 ≤ L)
    (ha : ∀ i, 0 ≤ α i) (pw : 0 < w) (goal : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Fin 4 → Measure Book} {C : ℝ},
      Measured r y K C → ObservationDomain v W w Λ A D →
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      Summary v R (SI.light*Λ) frac := by
  obtain ⟨_,_,one,_⟩ := inner u pe
  obtain ⟨_,_,two,_⟩ := outer u pe
  have : Finite PulseSpecies := Finite.of_injective position (by
    intro i j h
    cases i <;> cases j <;> first | rfl | contradiction)
  have e : 0 < frac/8 := by positivity
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    target g pe K one p (cell_meas v) (cell_volume v) ha i j pw e
  have b₀ := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    target g pe K two p (cell_meas v) (cell_volume v) ha i j pw e
  filter_upwards [a,b₀] with Λ a b₀ W S A D d r R C m obs law
  have sh := cell_quiet m.preserved.clear
  refine ⟨fun j => resident_positive m.preserved obs (law (position j)) (cell_meas v)
    (cell_volume v) sh,?_⟩
  intro j
  have h (i : Fin 4) : (R i).real (reaching (faces v) (SI.light*Λ)) ≤
      frac/8 * resident v R (SI.light*Λ) j + frac/8 * resident v R (SI.light*Λ) j := by
    have := (law i).finite
    exact (reaching_union _ _ _ _).trans (add_le_add
      (a i j m obs (law i) (law (position j)) sh)
      (b₀ i j m obs (law i) (law (position j)) sh))
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
