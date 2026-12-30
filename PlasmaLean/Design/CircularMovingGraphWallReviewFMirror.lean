/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFBase

/-! # Flat-face reflection and nullity of the boundary plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

open scoped Pointwise

def H : Set Space := {x | 0 < x 2}

def Hbar : Set Space := {x | 0 ≤ x 2}

def axis : Space →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

theorem open_H : IsOpen H := isOpen_lt continuous_const axis.continuous

theorem closed_Hbar : IsClosed Hbar := isClosed_le continuous_const axis.continuous

theorem plane_null : volume {x : Space | x 2 = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker axis.toLinearMap) ?_
  intro e
  have h : coordVec 2 ∈ LinearMap.ker axis.toLinearMap := e.symm ▸ Submodule.mem_top
  change coordVec 2 2 = 0 at h
  simp [coordVec] at h

def mirror : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {coordVec 2})ᗮ.reflection

@[simp] theorem mirror_mirror (x : Space) : mirror (mirror x) = x :=
  Submodule.reflection_reflection _ _

theorem mirror_formula (x : Space) : mirror x = x - (2 * x 2) • coordVec 2 := by
  rw [mirror,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp [coordVec,two_smul,neg_sub,two_mul,add_smul]

@[simp] theorem mirror_axis (x : Space) : mirror x 2 = -x 2 := by
  rw [mirror_formula]
  simp [coordVec]
  ring

theorem mirror_fixed {x : Space} (h : x 2 = 0) : mirror x = x := by
  simp [mirror_formula,h]

theorem mirror_mem {x : Space} : mirror x ∈ H ↔ x 2 < 0 := by
  simp [H]

theorem mirror_emb : MeasurableEmbedding mirror :=
  mirror.toHomeomorph.measurableEmbedding

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
