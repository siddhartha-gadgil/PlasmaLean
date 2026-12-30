/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticBracket

/-! # Bounds for the angular terms without a lower momentum cutoff -/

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

def gain (k : Collar B) (ℓ : ℝ) (i : Fin 4) := k.A / |Collar.coupling i * ℓ|

theorem gain_nonneg (k : Collar B) (ℓ : ℝ) (i : Fin 4) : 0 ≤ gain k ℓ i :=
  div_nonneg k.nonnegA (abs_nonneg _)

theorem correction_le (m : Mask k) (i : Fin 4) {x : Space}
    (a : ℓ⁻¹ • x ∈ k.strip (k.δ/2)) :
    ‖correction m ℓ i x‖ ≤ gain k ℓ i := by
  rw [correction_eq m i a,norm_smul,Real.norm_eq_abs,abs_inv,gain,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (k.size _ (k.strip_subset (half_lt_self k.positive) a))
    (abs_nonneg _)

theorem bracket_cap (m : Mask k) (a : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2))
    (p : 0 ≤ frequency y i s) :
    Jet.bracket (frequency y i) (variableJet m ℓ i y) (variableJet m ℓ i y) s ∈
    Icc 0 (frequency y i s * ‖s.2.2‖^2 * gain k ℓ i ^ 2) := by
  constructor
  · exact mul_nonneg p (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [bracket_eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  apply (sub_le_self _ (sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (correction_le m i a) 2) (sq_nonneg _)

theorem bracket_detector (m : Mask k)
    (a : (detector m ℓ i y).1 s ≤ (2*r)^2) (h : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2))
    (p : 0 ≤ frequency y i s) :
    |Jet.bracket (frequency y i) (detector m ℓ i y) (detector m ℓ i y) s| ≤
      16*r^2 * (frequency y i s * ‖s.2.2‖^2 * gain k ℓ i ^ 2) := by
  obtain ⟨l,b⟩ := bracket_cap m h p
  rw [detector_eq] at a
  have d := (le_add_of_nonneg_right (sq_nonneg _)).trans a
  rw [bracket_square,abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith only [d]) b l (by positivity)

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
