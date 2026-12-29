/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterAffine

/-! # Area-weighted control of arbitrary affine displacements -/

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

namespace Outer

namespace Affine

variable {S z : ℝ → ℝ → ℝ} {Ψ : Space ≃ₜ Space} {o : CurvedFace}
variable {d e : ℝ × Space} {c : Space}


def component (Ψ : Space ≃ₜ Space) (o : CurvedFace) (d : ℝ × Space) (x : Plane) :=
  ⟪change d (movedPoint Ψ o x),movedNormal Ψ o x⟫

def cost (Ψ : Space ≃ₜ Space) (o : CurvedFace) (d : ℝ × Space) :=
  weightedRow o (component Ψ o d) (component Ψ o d)

variable (h : EmbeddedTorus S z) (a : RegularMove Ψ) (b : movedPoint Ψ o = Forms.torusMap S z)
include h a b

theorem component_continuous (d : ℝ × Space) : Continuous (component Ψ o d) := by
  have g : Continuous (movedPoint Ψ o) := b.symm ▸ h.contDiff_torusMap.continuous
  exact ((smooth d).continuous.comp g).inner (a.normal_smooth o).continuous

omit a in
theorem component_periodic (d : ℝ × Space) : Periodic (component Ψ o d) := by
  have e {p q : Plane} (i : Forms.torusMap S z p = Forms.torusMap S z q) :
      component Ψ o d p = component Ψ o d q := by
    have j : movedPoint Ψ o p = movedPoint Ψ o q := b ▸ i
    rw [component,component,j,movedNormal_descends Ψ o _ _ (Ψ.injective j)]
  constructor
  · intro x y
    exact e (by simpa using h.torusMap_add_θ (x,y))
  intro x y
  exact e (by simpa using h.torusMap_add_φ (x,y))

theorem definite (n : d ≠ 0) : 0 < cost Ψ o d := by
  refine lt_of_le_of_ne (weightedRow_nonneg o _) (fun e => n ?_)
  have i := weightedRow_definite o (component_continuous h a b d)
    (component_periodic h b d) e.symm
  apply zero_of_tangent h
  intro x
  have f : ⟪change d (Forms.torusMap S z x),movedNormal Ψ o x⟫ = 0 := by
    rw [← b]
    exact congrFun i x
  exact tangent_of_normal_zero (h.immersion x) (a.normal_unit o x)
    (fun y => a.tangent_perp o (congrFun b) x ⟨y,rfl⟩) f

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
