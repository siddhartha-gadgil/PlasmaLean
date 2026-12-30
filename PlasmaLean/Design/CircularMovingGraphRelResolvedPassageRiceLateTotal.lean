/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateCover

/-! # Sum over all windows on the same occupation measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ : ℝ} {R : Measure Book}

theorem summed (f : Bounds m C) (u : Width k i C P ℓ t r Δ)
    (c : Smooth k) (a : Aligned k y ℓ) (e : ∀ s, frequency y i s = t / ‖s.2.2‖^3)
    (d : Cuts.Regular D) (h : Kinetic.Process D y i R) (g : U ⊆ k.sheet)
    (j : ∀ᵐ z ∂R, Cap k ℓ z P)
    (p : ∀ᵐ s ∂Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P)
    (w : ∀ᵐ s ∂Kinetic.occupied D y i 0 10, s ∈ zoneCap k ℓ P) (J : Finset ℕ) :
    (∑ n ∈ J, R.real (seen U ℓ Δ (n*Δ))) ≤
      (Kinetic.incoming D y i 0 10).real {s | s.2.1 ∈ shell k ℓ r} * 9 +
      (Kinetic.occupied D y i 0 10).real {s | s.2.1 ∈ shell k ℓ r} * 9 * (2/Δ) := by
  have := incoming_finite d y i 0 10
  have := occupied_finite d y i 0 10
  refine le_trans (Finset.sum_le_sum (fun n _ => seen_bound f u c a e d h g j p w (n*Δ))) ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have q := shell_meas k ℓ r
  have x := u.duration.1
  exact add_le_add (sum_charge q x J)
    (mul_le_mul_of_nonneg_right (sum_charge q x J) (by positivity))

def debt (R : Measure Book) (U : Set Space) (ℓ Δ : ℝ) (J : Finset ℕ) (z : Book) :=
  ∑ n ∈ J, (toMeasurable R (seen U ℓ Δ (n*Δ))).indicator (fun _ => (1:ℝ)) z

theorem debt_integral [IsFiniteMeasure R] (U : Set Space) (ℓ Δ : ℝ) (J : Finset ℕ) :
    Integrable (debt R U ℓ Δ J) R ∧
    (∫ z, debt R U ℓ Δ J z ∂R) = ∑ n ∈ J, R.real (seen U ℓ Δ (n*Δ)) := by
  have g (n : ℕ) (_ : n ∈ J) := (integrable_const (μ:=R) (1:ℝ)).indicator
    (measurableSet_toMeasurable R (seen U ℓ Δ (n*Δ)))
  refine ⟨integrable_finsetSum J g,?_⟩
  unfold debt
  rw [integral_finsetSum _ g]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_indicator (measurableSet_toMeasurable _ _),setIntegral_const,
    smul_eq_mul,mul_one,Measure.real,measure_toMeasurable]
  rfl

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
