/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticDrift

/-! # Exact angular quadratic variation of the magnetic detector -/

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

theorem angular_square (p v : Space) :
    ∑ j, ⟪axisVelocity j p,v⟫ * ⟪axisVelocity j p,v⟫ =
      ‖p‖^2 * ‖v‖^2 - ⟪p,v⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  simp [axisVelocity]
  ring

theorem bracket_eq (m : Mask k) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase) :
    Jet.bracket (frequency y i) (variableJet m ℓ i y) (variableJet m ℓ i y) s =
      frequency y i s * (‖s.2.2‖^2 * ‖correction m ℓ i s.2.1‖^2 -
        ⟪s.2.2,correction m ℓ i s.2.1⟫^2) := by
  rw [← angular_square]
  simp [Jet.bracket,variableJet,scalar,moment]

theorem bracket_square (m : Mask k) (ℓ : ℝ) (y : SI.System W) (i : Fin 4) (s : Phase) :
    Jet.bracket (frequency y i) (detector m ℓ i y) (detector m ℓ i y) s =
      4 * (variableJet m ℓ i y).1 s ^ 2 *
        Jet.bracket (frequency y i) (variableJet m ℓ i y) (variableJet m ℓ i y) s := by
  simp only [Jet.bracket,detector,scalar,Jet.product,Prod.snd_add,Pi.add_apply,
    Pi.zero_apply,add_zero,Fin.sum_univ_three]
  ring

theorem detector_drift (m : Mask k) (i : Fin 4) (y : SI.System W)
    (a : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) :
    (detector m ℓ i y).2.1 s = 2 * (variableJet m ℓ i y).1 s *
      (variableJet m ℓ i y).2.1 s + 2 *
        Jet.bracket (frequency y i) (variableJet m ℓ i y) (variableJet m ℓ i y) s := by
  simp [detector,Jet.product,scalar,guard_deriv m a]
  ring

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
