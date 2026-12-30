/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticVariation

/-! # Separate geometric drift, electromagnetic error and angular drag -/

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

/-- Geometry term for a shell of adjusted half-width 2r. The two
local speed and momentum bounds apply only in the collar. -/
def geometric (k : Collar B) (ℓ : ℝ) (i : Fin 4) (P V r : ℝ) :=
  3 * (k.G * (V/ℓ)) * r + P / |Collar.coupling i * ℓ| * k.C * (V/ℓ)

theorem geometric_nonneg (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 ≤ P)
    (v : 0 ≤ V) (a : 0 < r) : 0 ≤ geometric k ℓ i P V r := by
  have b := k.nonnegG
  have c := k.nonnegC
  unfold geometric
  positivity

theorem Window.near (u : Window k i ℓ P r) {x : Space} (w : x ∈ k.strip (3*r)) :
    x ∈ k.strip (k.δ/2) :=
  ⟨w.1,w.2.trans (by linarith only [u.1,u.2.2])⟩

theorem geometric_le (u : Window k i ℓ P r) (l : 0 < ℓ)
    {x p v : Space} (a : x ∈ k.strip (3*r)) (z : ‖p‖ ≤ P) (f : ‖v‖ ≤ V) :
    |k.drift (Collar.coupling i*ℓ) x (ℓ⁻¹ • v) p| ≤ geometric k ℓ i P V r := by
  have j := k.strip_subset (half_lt_self k.positive) (u.near a)
  have w := Collar.speed_reference l f
  have t := k.radial_bound j w
  have h := mul_le_mul_of_nonneg_left a.2
    (mul_nonneg k.nonnegG ((norm_nonneg _).trans w))
  unfold Collar.drift geometric
  refine (abs_add_le _ _).trans (add_le_add ?_ (k.residual _ j w z))
  exact (t.trans h).trans_eq (by ring)

theorem variable_le (m : Mask k) (u : Window k i ℓ P r) (l : 0 < ℓ)
    (a : ℓ⁻¹ • s.2.1 ∈ k.strip (3*r)) (p : ‖s.2.2‖ ≤ P)
    (v : ‖SI.speed i s.2.2‖ ≤ V) (n : 0 ≤ frequency y i s) :
    |(variableJet m ℓ i y).2.1 s| ≤
      geometric k ℓ i P V r + (k.A/ℓ) * ‖mismatch B ℓ y i s‖ +
        2 * gain k ℓ i * (frequency y i s * ‖s.2.2‖) := by
  have b := u.near a
  rw [variable_drift m l y i b]
  refine (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (geometric_le u l a p v) ?_)) ?_)
  · rw [abs_mul,abs_of_pos (inv_pos.mpr l)]
    have j := k.size _ (k.strip_subset (half_lt_self k.positive) b)
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left j (norm_nonneg _))) (inv_pos.mpr l).le).trans_eq (by ring)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * frequency y i s)]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (correction_le m i b) (norm_nonneg _))) (by positivity)).trans_eq
    (by ring)

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
