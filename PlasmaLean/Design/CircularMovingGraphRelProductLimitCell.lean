/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSigned
public import PlasmaLean.Design.CircularMovingGraphRelGateLaw

/-! # Fixed-ball limits for all controlled species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

/-- Physical bounds on a single stopped cell. The two phase ceilings are
separate, as in the positive mild evolution. -/
structure StoppedCell (P : Parameters) (s : Sensors) (R : ℝ) (u : Mild.Cell) : Prop where
  box : Box s.v.M u
  fuel : Ceiling fuels P.A u
  support : ∀ᵐ y ∂Flight.Species.μ, y.2 ∉ closedBall (0:Space) R → u y = 0

/-- Convergence supplied by all six velocity averages on a fixed ball.
Continuous windows suffice. No positive electron density is assumed. -/
structure CellLimit (P : Parameters) (s : Sensors) (R : ℝ)
    (v : ℕ → Mild.Cell) (u : Mild.Cell) : Prop where
  fast : Continuous s.w.χ
  outer : Continuous s.v.χ
  seq : ∀ n, StoppedCell P s R (v n)
  limit : StoppedCell P s R u
  averages : ∀ i : Fin 6, ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => ∫ x, φ x * v n (i,x) ∂Average.ν R) atTop
      (𝓝 (∫ x, φ x * u (i,x) ∂Average.ν R))

variable {P : Parameters} {R : ℝ} {s : Sensors} {v : ℕ → Mild.Cell} {u : Mild.Cell}

/-- The same hypotheses apply to the explicit smooth radial sensor windows. -/
theorem CellLimit.radial {M L : ℝ} (m : 0 ≤ M) (l : Collision.A + 7000 ≤ L)
    (a : ∀ n, StoppedCell P (Sensors.radial M m L l) R (v n))
    (b : StoppedCell P (Sensors.radial M m L l) R u)
    (j : ∀ i : Fin 6, ∀ φ : Space → ℝ, Continuous φ →
      Tendsto (fun n => ∫ x, φ x * v n (i,x) ∂Average.ν R) atTop
        (𝓝 (∫ x, φ x * u (i,x) ∂Average.ν R))) :
    CellLimit P (Sensors.radial M m L l) R v u :=
  ⟨(Window.fast_smooth M m).continuous,(Window.outer_smooth M m L).continuous,a,b,j⟩

/-- The fast transfer clip is also inactive on the physical box. -/
theorem StoppedCell.fast (h : StoppedCell P s R u) : Box s.w.M u := by
  rw [s.shared]
  exact h.box

/-- The mild fuel ceiling ensures that the accepted physical channel is
unmodified by the local bounds. -/
theorem StoppedCell.fuels (h : StoppedCell P s R u) : Fuels P u :=
  fun i e => ae_restrict_of_ae ((species_ae h.fuel i).mono fun _ a => a e)

/-- Exact extension of the stopped integral to every larger ball, or to
the full momentum space. -/
theorem StoppedCell.extend (h : StoppedCell P s R u) {L : ℝ} (r : R ≤ L)
    (i : Fin 6) (φ : Space → ℝ) :
    (∫ x, φ x * u (i,x) ∂Average.ν L) = ∫ x, φ x * u (i,x) := by
  rw [Average.ν,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [species_ae h.support i] with x a
  by_cases e : x ∈ closedBall (0:Space) L
  · rw [indicator_of_mem e]
  · have z := a (fun b => e (closedBall_subset_closedBall r b))
    simp only [indicator_of_notMem e,z,mul_zero]

/-- Full-space convergence against one continuous test on one species. -/
theorem CellLimit.slot (h : CellLimit P s R v u) (i : Fin 6)
    {φ : Space → ℝ} (c : Continuous φ) :
    Tendsto (fun n => ∫ x, φ x * v n (i,x)) atTop (𝓝 (∫ x, φ x * u (i,x))) := by
  simpa only [fun n => (h.seq n).extend le_rfl i φ,h.limit.extend le_rfl i φ] using
    h.averages i φ c

/-- Passage to the pair limit does not require enlarging the physical stop.
We extend *observations* by zero if the stop lies below the incident cutoff. -/
theorem CellLimit.narrow (h : CellLimit P s R v u) :
    Narrow P (max R 62000) v u := by
  refine ⟨le_max_right _ _,fun n => fuelBox_of_slots (h.seq n).fuel,
    fuelBox_of_slots h.limit.fuel,?_⟩
  intro i _ φ c
  simp_rw [fun n => (h.seq n).extend (le_max_left R 62000) i φ,
    h.limit.extend (le_max_left R 62000) i φ]
  exact h.slot i c

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
