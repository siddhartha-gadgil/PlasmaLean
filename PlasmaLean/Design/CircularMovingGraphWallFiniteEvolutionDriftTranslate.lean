/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftEnergy

/-! # Translation of an embedded magnetic torus parallel to the vertical axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

open Stress

def rise (a : ℝ) : Space := a • coordVec 2

def raised (a : ℝ) (z : ℝ → ℝ → ℝ) := fun θ φ => z θ φ + a

theorem rise_ne {a : ℝ} (h : a ≠ 0) : rise a ≠ 0 := by
  intro e
  have j := congrArg (fun x : Space => x 2) e
  simp [rise,coordVec] at j
  exact h j

theorem rise_scale (s a : ℝ) : s • rise a = rise (s*a) := by
  rw [rise,rise,smul_smul]

theorem cyl_rise (a r θ y : ℝ) : cylPoint r θ (y+a) = cylPoint r θ y + rise a := by
  ext k
  fin_cases k <;> simp [cylPoint,rise,coordVec]

theorem map_rise (a : ℝ) (R z : ℝ → ℝ → ℝ) :
    torusMap R (raised a z) = fun q => torusMap R z q + rise a :=
  funext fun _ => cyl_rise ..

variable {ι : ℝ} {B : Space → Space} {R z : ℝ → ℝ → ℝ}

theorem embedded_rise (h : EmbeddedTorus R z) (a : ℝ) : EmbeddedTorus R (raised a z) := by
  refine ⟨⟨h.contDiff_R,h.contDiff_z.add contDiff_const,h.per_θ_R,
    fun x y => congrArg (· + a) (h.per_θ_z x y),h.per_φ_R,
    fun x y => congrArg (· + a) (h.per_φ_z x y)⟩,?_,?_⟩
  · intro x y e
    rw [map_rise] at e
    exact h.injective x y (add_right_cancel e)
  intro x y w e
  rw [map_rise,fderiv_add_const] at e
  exact h.immersion x e

theorem flow_rise (h : FieldTorus B R z ι) (a : ℝ) :
    FieldTorus (fun x => B (x - rise a)) R (raised a z) ι := by
  refine ⟨h.continuous_R,h.continuous_z.add continuous_const,h.R_pos,h.per_θ_R,
    fun x y => congrArg (· + a) (h.per_θ_z x y),h.per_φ_R,
    fun x y => congrArg (· + a) (h.per_φ_z x y),?_⟩
  intro x y
  obtain ⟨c,e⟩ := h.flow x y
  refine ⟨c,?_⟩
  simp only [raised,cyl_rise,add_sub_cancel_right]
  exact e.add_const _

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
