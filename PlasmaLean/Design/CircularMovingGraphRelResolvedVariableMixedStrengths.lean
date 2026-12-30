/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSpeciesAllowance

/-! # A common pressure contact cap for mixed low and high angular strengths -/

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


def mixedAllowance (C ℓ : ℝ) (α : Fin 6 → ℝ) :=
  ∑ i : Fin 4, allowance C ℓ (α i.castSucc.castSucc)

/-- One simultaneous estimate on both pressure faces. The charged species
may have completely different angular strengths, including zero. -/
theorem mixed_strengths (g : Radials b y L hi) (pe : 0 < ε)
    (p : 0 ≤ L) (pw : 0 < w) :
    ∃ X > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {W S A D}
      {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {R : Fin 4 → Measure Book} {K C : ℝ},
      (∀ m, 0 ≤ α m) → Measured r y K C → ObservationDomain v W w Λ A D →
      (∀ i, Gross.Tree.Kinetic.Process D r.system i (R i)) →
      Summary v R (SI.light*Λ) (mixedAllowance X (SI.light*Λ) α) := by
  have : Finite PulseSpecies := Finite.of_injective position (by
    intro i j e
    cases i <;> cases j <;> first | rfl | contradiction)
  choose X _ h using species_allowance g pe p pw
  obtain ⟨Y,e⟩ := (Set.finite_range (Function.uncurry X)).bddAbove
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j => h i j
  refine ⟨max 1 Y,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [a] with Λ z W S A D α d r R K C ha m obs law
  have l := mul_pos light_pos d.length
  have f (j : PulseSpecies) : 0 < resident v R (SI.light*Λ) j :=
    resident_positive m.preserved obs (law (position j)) (cell_meas v)
      (cell_volume v) (cell_quiet m.preserved.clear)
  refine ⟨f,?_⟩
  intro j
  rw [mixedAllowance,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  have u : X i j ≤ Y := e (mem_range_self (i,j))
  exact (z i j ha m obs law).trans
    (mul_le_mul_of_nonneg_right (allowance_mono l (u.trans (le_max_right _ _)) _) (f j).le)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
