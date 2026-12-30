/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticInward

/-! # A magnetic drift budget at one point in phase space -/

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

/-- The force term measures only the deviation of the actual force
from the Lorentz force in the reference magnetic field. -/
def budget (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V r : ℝ)
    (y : SI.System W) (s : Phase) :=
  5/(2*r) * geometric k ℓ i P V r +
  5*k.A/(2*r*ℓ) * ‖mismatch B ℓ y i s‖ +
  5 * gain k ℓ i / r * (frequency y i s * ‖s.2.2‖) +
  32 * gain k ℓ i ^ 2 / (3*r^2) * (frequency y i s * ‖s.2.2‖^2)

theorem budget_nonneg (k : Collar B) (l : 0 < ℓ) (p : 0 ≤ P) (b : 0 ≤ V)
    (pr : 0 < r) (q : 0 ≤ frequency y i s) :
    0 ≤ budget k ℓ i P V r y s := by
  have a := k.nonnegA
  have u := gain_nonneg k ℓ i
  have j := geometric_nonneg k i l p b pr
  unfold budget
  positivity

theorem shell_bound (m : Mask k) (u : Window k i ℓ P r)
    (l : 0 < ℓ) (v : Speed i P V) (q : 0 ≤ frequency y i s)
    (j : ℓ⁻¹ • s.2.1 ∈ k.Ω → ‖s.2.2‖ ≤ P)
    (e : (detector m ℓ i y).1 s ≤ (2*r)^2) :
    5/(8*r^2) * max (-(detector m ℓ i y).2.1 s) 0 +
      2/(3*(r^2)^2) * |Jet.bracket (frequency y i)
        (detector m ℓ i y) (detector m ℓ i y) s| ≤ budget k ℓ i P V r y s := by
  have w := (localized u e j).1
  have h := u.near w
  have a := j (k.strip_subset (half_lt_self k.positive) h)
  have z := u.1
  have b := (negative_drift m z e h q).trans (mul_le_mul_of_nonneg_left
    (variable_le m u l w a (v _ a) q) (by positivity))
  refine (add_le_add (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 5/(8*r^2)))
    (mul_le_mul_of_nonneg_left (bracket_detector m e h q)
      (by positivity : 0 ≤ 2/(3*(r^2)^2)))).trans_eq ?_
  unfold budget
  field_simp
  ring

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
