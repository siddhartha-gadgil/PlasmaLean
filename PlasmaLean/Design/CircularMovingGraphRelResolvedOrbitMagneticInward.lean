/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticError

/-! # The inward generator estimate drops a favorable diffusion term -/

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
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable {m : Mask k} {r P V : ℝ}

theorem negative_drift (m : Mask k) (p : 0 < r)
    (a : (detector m ℓ i y).1 s ≤ (2*r)^2) (h : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2))
    (n : 0 ≤ frequency y i s) :
    max (-(detector m ℓ i y).2.1 s) 0 ≤ 4*r * |(variableJet m ℓ i y).2.1 s| := by
  have j := (bracket_cap m h n).1
  rw [detector_eq] at a
  have e := (le_add_of_nonneg_right (sq_nonneg _)).trans a
  have l := abs_le.mpr (abs_le_of_sq_le_sq' e (by positivity))
  rw [detector_drift m i y h]
  apply max_le _ (by positivity)
  refine (neg_le_neg (le_add_of_nonneg_right (mul_nonneg (by norm_num) j))).trans ?_
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (by linarith only [l]) (abs_nonneg _)

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
