/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidRadial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidSpatial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidResidue

/-! # A test height corrected for angular diffusion -/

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
namespace Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable (m : Mask k) (ℓ : ℝ) (i : Fin 4) (t : ℝ) (y : SI.System W)

def test :=
  scalar i (height m ℓ) +
    Jet.product (frequency y i) (radialJet y i t) (moment y i (vector m ℓ))

def sensor :=
  Jet.product (frequency y i) (test m ℓ i t y) (test m ℓ i t y) +
    scalar i (guard m ℓ)

theorem test_mem (c : Smooth k) (q : 0 < t) :
    test m ℓ i t y ∈ tests y i := by
  have d : ContDiff ℝ ∞ (fun x : Space => ℓ⁻¹ • x) := contDiff_id.const_smul _
  exact (tests y i).add_mem (scalar_mem y i ((m.regular c.level).comp d))
    ((Kinetic.closed y i).mul _ (radial_mem y i q) _
      (moment_mem y i (vector_smooth m c ℓ)))

theorem sensor_mem (c : Smooth k) (q : 0 < t) :
    sensor m ℓ i t y ∈ tests y i := by
  have a := test_mem m ℓ i t y c q
  refine (tests y i).add_mem ((Kinetic.closed y i).mul _ a _ a) (scalar_mem y i ?_)
  have h := m.smooth
  unfold guard
  fun_prop

theorem value (s : Phase) :
    (test m ℓ i t y).1 s =
      height m ℓ s.2.1 + weight i t s.2.2 * ⟪s.2.2, vector m ℓ s.2.1⟫ := by
  simp [test,Jet.product,scalar,moment,radial_value]

theorem sensor_eq (s : Phase) :
    (sensor m ℓ i t y).1 s =
      ((test m ℓ i t y).1 s)^2 + (k.δ * (1-m.η (ℓ⁻¹ • s.2.1)))^2 := by
  rw [pow_two]
  rfl

theorem square (s : Phase) :
    Jet.bracket (frequency y i) (sensor m ℓ i t y) (sensor m ℓ i t y) s =
      4 * (test m ℓ i t y).1 s ^ 2 *
        Jet.bracket (frequency y i) (test m ℓ i t y) (test m ℓ i t y) s := by
  simp only [Jet.bracket,sensor,scalar,Jet.product,Prod.snd_add,Pi.add_apply,
    Pi.zero_apply,add_zero,Fin.sum_univ_three]
  ring

theorem slope (a : ℓ⁻¹ • s.2.1 ∈ k.strip (k.δ/2)) :
    (sensor m ℓ i t y).2.1 s = 2 * (test m ℓ i t y).1 s *
      (test m ℓ i t y).2.1 s + 2 *
        Jet.bracket (frequency y i) (test m ℓ i t y) (test m ℓ i t y) s := by
  simp [sensor,Jet.product,scalar,guard_deriv m a]
  ring

end Magnetic.Rapid
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
