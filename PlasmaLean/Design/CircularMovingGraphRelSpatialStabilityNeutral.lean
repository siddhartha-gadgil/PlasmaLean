/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbDevice

/-! # Neutral changes of the six-species launch without parity constraints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

namespace Stability

variable {q : Fin 6 → ℝ} {M P R δ : ℝ} {w w' : Total}

/-- A pointwise relative perturbation may alter the number of every
species and the local stress. Neutrality permits the original Maxwell
launch. The size bound includes the previously empty cells. -/
structure Neutral (q : Fin 6 → ℝ) (δ : ℝ) (w w' : Total) : Prop where
  near : Perturb.Near univ δ w w'
  charge : ∀ᵐ x, Species.density q w' x = 0

/-- A change of zero amplitude fixes the distribution. -/
theorem Neutral.rigid (a : Neutral q 0 w w') : w' = w := a.near.zero

/-- Arbitrary signs and species dependence are permitted. The
reference density bound doubles, while both support radii are fixed. -/
theorem Neutral.start (s : Start q M P R w) (a : Neutral q δ w w') (d : δ ≤ 1) :
    Start q (2*M) P R w' := by
  have b : ∀ᵐ z ∂ν, w' z ∈ Icc 0 (2*w z) := by
    filter_upwards [a.near,s.box] with z h m
    have e := abs_le.mp (h.1.trans (mul_le_mul_of_nonneg_right d (abs_nonneg _)))
    rw [one_mul,abs_of_nonneg m.1] at e
    constructor <;> linarith only [e.1,e.2]
  refine ⟨?_,?_,?_,?_,a.charge⟩
  · filter_upwards [b,s.box] with z h m
    exact ⟨h.1,h.2.trans (by linarith only [m.2])⟩
  · apply (s.two.norm.const_mul (2:ℝ)).mono' (Lp.memLp w').aestronglyMeasurable
    filter_upwards [b,s.box] with z h m
    simpa only [Real.norm_of_nonneg h.1,Real.norm_of_nonneg m.1] using h.2
  · filter_upwards [a.near.vacant,s.spatial] with z h j l
    exact h (j l)
  · filter_upwards [a.near.vacant,s.momentum] with z h j l
    exact h (j l)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
