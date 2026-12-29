/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteWeak

/-! # Density, signed sources, Lorentz force and angular diffusion on the extended clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

def turn (k : ℝ) (Ω : (Space → ℝ) → Space → ℝ) (h : Space → ℝ) (z : Space) :=
  k⁻¹ * Ω h z

theorem phase (p : 0 < k) (u : Capped W) {h : Space → ℝ} (c : ContDiff ℝ ∞ h) :
    Weak (region k W) (k*10) u.R
      (Cuts.part (pull k k⁻¹ u.f) h)
      (Cuts.forcing (pull k k⁻¹ u.f) (pull k (k⁻¹^2) u.S) (pull k k⁻¹ u.A) (turn k u.Ω) h)
      (Cuts.transport (pull k k⁻¹ u.f) u.V h) := by
  have i : Cuts.part (pull k k⁻¹ u.f) h = pull k k⁻¹ (Cuts.part u.f h) := by
    funext t x z
    simp only [Cuts.part,pull,smul_eq_mul]
    ring
  have j : Cuts.forcing (pull k k⁻¹ u.f) (pull k (k⁻¹^2) u.S)
      (pull k k⁻¹ u.A) (turn k u.Ω) h =
      pull k (k⁻¹^2) (Cuts.forcing u.f u.S u.A u.Ω h) := by
    funext t x z
    simp only [Cuts.forcing,pull,turn,map_smul,smul_eq_mul]
    ring
  have l : Cuts.transport (pull k k⁻¹ u.f) u.V h =
      pull k k⁻¹ (Cuts.transport u.f u.V h) := by
    funext t x z
    simp only [Cuts.transport,pull,smul_eq_mul,smul_smul]
    rw [mul_left_comm]
  rw [i,j,l]
  exact weak p (u.parts c) (u.forces c) (u.flows c) (u.law _ c)

def field (k : ℝ) (E : ℝ → Space → Space) (t : ℝ) (z : Space) :=
  k⁻¹ • E (t/k) (back k z)

theorem lorentz (k q : ℝ) (i : Fin 4) (E B z : Space) :
    SI.force q i (k⁻¹ • E) (k⁻¹ • B) z = k⁻¹ • SI.force q i E B z := by
  rw [SI.force,SI.force]
  simp only [cross_smul_right,← smul_add]
  exact smul_comm _ _ _

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
