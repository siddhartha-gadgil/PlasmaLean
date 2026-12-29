/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCore

/-! # Exact volume law for the moving inner plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

open Drift
open scoped Pointwise

variable {s : ℝ}

theorem Slice.image (h : Slice φ k P t) (d : Cut φ D E) {A : Set Space}
    (m : A ⊆ closure D) : P t '' A = (a k t) • A := by
  have e : EqOn (P t) (fun x => a k t • x) A :=
    fun x hx => (h.core_state d (m hx) 0).1
  exact e.image_eq.trans Set.image_smul

theorem Slice.core_volume (h : Slice φ k P t) (d : Cut φ D E) :
    volume.real (P t '' D) = a k t ^ 3 * volume.real D := by
  rw [h.image d subset_closure,Measure.real,Measure.addHaar_smul_of_nonneg _ h.scale.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h.scale.le _)]
  simp only [Measure.real,Space,finrank_euclideanSpace_fin]

theorem Slice.volume_difference (h : Slice φ k P t) (g : Slice φ k P s) (d : Cut φ D E) :
    volume.real (P t '' D) - volume.real (P s '' D) =
      k * (t-s) * (a k t ^ 2 + a k t * a k s + a k s ^ 2) * volume.real D := by
  rw [h.core_volume d,g.core_volume d]
  unfold a
  ring

theorem Slice.volume_ne (h : Slice φ k P t) (g : Slice φ k P s) (d : Cut φ D E)
    (n : k ≠ 0) (w : t ≠ s) (p : 0 < volume.real D) :
    volume.real (P t '' D) ≠ volume.real (P s '' D) := by
  apply sub_ne_zero.mp
  rw [h.volume_difference g d]
  have z : 0 < a k t ^ 2 + a k t * a k s + a k s ^ 2 :=
    add_pos (add_pos (pow_pos h.scale _) (mul_pos h.scale g.scale)) (pow_pos g.scale _)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero n (sub_ne_zero.mpr w)) z.ne') p.ne'

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
