/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2ThinWork

/-! # The weak flux condition forces tangency wherever a height is nonzero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


namespace Thin
variable {i o : CurvedFace} {A : Map3} {f : Label} {E : ℝ} {U : Set Space}

theorem normal_zero (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (cp : IsCompact (closure U)) (h : Square f) (a : Continuous A)
    (t : ∀ T, ClosedTest (closure U) T → (∀ q, T (o.toTestFace.map q) = 0) →
      (i.loadWork f A T)^2 ≤ E * ∫ x in U, ‖T x‖^2) :
    ∀ᵐ q ∂cellMeasure, f q * ⟪A q,i.N q⟫ = 0 := by
  let g := fun q => f q * ⟪A q,i.N q⟫
  have m : Square g := mul_mem h (a.inner i.cn)
  have k := (tendsto_const_nhds (x := m.toLp g)).inner (𝕜:=ℝ) (converges m)
  have z : ⟪m.toLp g,m.toLp g⟫ = 0 := by
    refine tendsto_nhds_unique k ?_
    apply tendsto_const_nhds.congr'
    filter_upwards with S
    rw [pairing]
    exact (annihilate off cp t (b := approx g S) (facePoly_real_smooth _ _) (periodic _ _)).symm
  have u := inner_self_eq_zero.mp z
  have l := m.coeFn_toLp
  rw [u] at l
  exact l.symm.trans (Lp.coeFn_zero _ _ _)
end Thin

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
