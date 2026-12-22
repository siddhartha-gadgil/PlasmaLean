/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCell
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # A volume-preserving linear equivalence from box to spatial coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

theorem box_equiv : ∃ e : BoxPoint ≃L[ℝ] Space, MeasurePreserving e volume volume := by
  let P := WithLp 2 (ℝ × ℝ)
  let Z := WithLp 2 (ℝ × P)
  let a : BoxPoint ≃L[ℝ] ℝ × P := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let b : (ℝ × P) ≃L[ℝ] Z := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ P).symm
  have rank : Module.finrank ℝ Z = 3 := by
    rw [b.toLinearEquiv.finrank_eq.symm,a.toLinearEquiv.finrank_eq.symm]
    simp [BoxPoint,Plane,Module.finrank_prod]
  let c : Z ≃ₗᵢ[ℝ] Space := ((stdOrthonormalBasis ℝ Z).reindex (finCongr rank)).repr
  have ha : MeasurePreserving a volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (WithLp.volume_preserving_toLp ℝ ℝ)
  have hb : MeasurePreserving b volume volume := WithLp.volume_preserving_toLp ℝ P
  exact ⟨(a.trans b).trans c.toContinuousLinearEquiv,c.measurePreserving.comp (hb.comp ha)⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
