/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRescaled

/-! # Radial error in rescaled coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

private theorem quadratic_increment (A B s k : ℝ) (x r : Plane) :
    energy A B (x + s^2 • (k • tangentMap A B x) + s^3 • r) =
    energy A B x + s^3 * (ellipseDot A B x r +
      s * energy A B (k • tangentMap A B x + s • r)) := by
  simp [energy,ellipseDot,tangentMap]
  ring

theorem rescaled_energy (A B τ : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (R : ℝ × Plane → Plane) (hr : ∀ z, ∀ n : ℕ, ContDiffAt ℝ n R (0,z)) :
    ∃ P : ℝ × Plane → ℝ, (∀ z, ∀ n : ℕ, ContDiffAt ℝ n P (0,z)) ∧
      ∀ w, energy A B (scaledImage A B τ R w) = energy A B w.2 + w.1^3 * P w := by
  refine ⟨fun w => ellipseDot A B (monodromy w.2) (R w) +
      w.1 * energy A B ((τ * energy A B w.2) • tangentMap A B (monodromy w.2) +
        w.1 • R w),?_,?_⟩
  · intro z n
    have c := hr z n
    have cm : ContDiff ℝ n monodromy := by unfold monodromy X Y Rotation.u Rotation.v; fun_prop
    unfold energy ellipseDot tangentMap
    fun_prop
  · intro w
    have e : energy A B (monodromy w.2) = energy A B w.2 := by
      unfold energy; rw [ellipse_invariant A B ha hb]
    simp only [scaledImage,quadratic_increment,e]

end PlasmaLean.Circular.Construction.Flow
