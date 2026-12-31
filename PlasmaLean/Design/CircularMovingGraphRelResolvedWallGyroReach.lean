/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroTravel

/-! # A conditional first-excursion inequality from an occupation test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

/-- The maximum is taken over the entire record, including flight
between observation times. -/
def crosses (χ : Space → ℝ) (r : ℝ) :=
  {z : Book | ∃ a : I, r < |rise χ z a|}

theorem first_excursion (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (h : u ∈ tests y i) (c : Continuous χ) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |u.1 z - χ z.2.1| ≤ C)
    (g : ∀ t : I, MeasurableSet[available t] G)
    (b : ∀ᵐ z ∂Q.restrict G, ∀ a : I, |along u.2.1 0 a z| ≤ L) (k : 0 < t) :
    (Q.restrict G).real (crosses χ (2 * C + L + t)) * t ^ 2 ≤
      ∫ z in G, jump u z ^ 2 ∂Q := by
  apply maximal q h g k
  filter_upwards [ae_restrict_of_ae (trajectory o q.toProcess h c p e), b] with z w d
  rintro ⟨a, l⟩
  exact ⟨a, by linarith only [w a, d a, l]⟩

theorem integrated_allowance (o : Cuts.Regular D) (q : Process D y i Q)
    (h : u ∈ tests y i) :
    ∀ᵐ z ∂Q, ∀ a : I, |along u.2.1 0 a z| ≤ Process.allowance 0 u z := by
  obtain ⟨_, m, j⟩ := Process.regularity o h
  filter_upwards [(q.integrable _ m j).1] with z b a
  rw [Process.allowance, zero_add, ← Real.norm_eq_abs, along]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure (Measure.restrict_mono_set _ inter_subset_right)
      (ae_of_all _ fun _ => norm_nonneg _) b.norm)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
