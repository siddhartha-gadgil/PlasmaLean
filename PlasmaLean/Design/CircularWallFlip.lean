/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSweepRadius

/-! # Both normal directions fill a neighbourhood of the interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace
variable (i : CurvedFace)

def flip : CurvedFace where
  toClockFace := i.toClockFace
  N := fun q => -i.N q
  cn := i.cn.neg
  unit q := by simp [i.unit]
  normal q v := by rw [inner_neg_right,i.normal,neg_zero]
  per d hd q := congrArg Neg.neg (i.per d hd q)

theorem flip_tube (r : ℝ) (q : Plane) : i.flip.tube (r,q) = i.tube (-r,q) := by
  simp [flip,tube,ray]

theorem tube_neighbourhood {d : ℝ} (pd : 0 < d) (q : Plane) :
    i.tube '' (Ioo (-d) d ×ˢ univ) ∈ 𝓝 (i.toTestFace.map q) := by
  have ds := (i.tube_analytic i.normal_analytic (0,q) trivial).hasStrictFDerivAt
  have top : (fderiv ℝ i.tube (0,q)).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp
      (i.tube_imm i.normal_analytic q))
  have u : Ioo (-d) d ×ˢ (univ : Set Plane) ∈ 𝓝 ((0:ℝ),q) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨neg_lt_zero.mpr pd,pd⟩,trivial⟩
  rw [show i.toTestFace.map q = i.tube (0,q) by simp [tube,ray],
    ← ds.map_nhds_eq_of_surj top]
  exact image_mem_map u

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
