/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerQuadrupole

/-! # Radial response coefficients at every momentum scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} {w : Space → ℝ}

def reciprocal (m l : ℝ) (u : Space) := (Collision.H m (l • u))⁻¹

def A (μ : Measure Space) := radiusMoment μ (fun _ => 1) 2 / 3

def R (μ : Measure Space) (m l : ℝ) := radiusMoment μ (reciprocal m l) 2 / 3

def R₂ (μ : Measure Space) (m l : ℝ) := (2/15)*radiusMoment μ (reciprocal m l) 4

theorem A_eq (μ : Measure Space) : A μ = (∫ u, ‖u‖^2 ∂μ) / 3 := by
  simp only [A,radiusMoment,one_mul]

theorem R_eq (μ : Measure Space) (m l : ℝ) :
    R μ m l = (∫ u, ‖u‖^2 / Collision.H m (l • u) ∂μ) / 3 := by
  simp only [R,radiusMoment,reciprocal,div_eq_inv_mul]

theorem R₂_eq (μ : Measure Space) (m l : ℝ) :
    R₂ μ m l = (2/15)*(∫ u, ‖u‖^4 / Collision.H m (l • u) ∂μ) := by
  simp only [R₂,radiusMoment,reciprocal,div_eq_inv_mul]

theorem reciprocal_radial (h : Radial μ w) {m : ℝ} (p : 0 < m) (l : ℝ) :
    Radial μ (reciprocal m l) := by
  refine ⟨h.spherical,h.bounded,?_,?_⟩
  · unfold reciprocal Collision.H
    exact (by fun_prop : Continuous (fun u : Space => Real.sqrt (m^2 + ‖l • u‖^2))).inv₀
      (fun u => by positivity)
  intro e u
  rw [reciprocal,reciprocal,Collision.H,Collision.H,norm_smul,norm_smul,e.norm_map]

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
