/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativeGradient

/-! # Relative boundary condition for the homotopy primitive -/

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

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

open MaterialPath

theorem primitive (c : ContDiff ℝ 2 (blend Φ χ)) (e : Φ x = χ x) (t : ℝ)
    (L : Space → Space) : MaterialPath.potential (blend Φ χ) L (t,x) = 0 := by
  have d := Material.time_direction (Y := fun s y => blend Φ χ (s,y)) c (by norm_num) t x
  have k : HasDerivAt (fun s => blend Φ χ (s,x)) 0 t := by
    simp only [fixed e]
    exact hasDerivAt_const t _
  have r : fderiv ℝ (blend Φ χ) (t,x) (1,0) = 0 := d.unique k
  rw [MaterialPath.potential,r,inner_zero_right]

theorem support (w : Small W Φ) (z : Small W χ) (t : ℝ) (L : Space → Space) :
    tsupport (fun x => MaterialPath.potential (blend Φ χ) L (t,x)) ⊆ W := by
  obtain ⟨V,h,_,_,p⟩ := w
  obtain ⟨X,g,_,_,q⟩ := z
  apply Subset.trans _ (union_subset p q)
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra m
  have a := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport V from fun k => m (.inl k))
  have b := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport X from fun k => m (.inr k))
  exact hx (primitive (smooth h g) (by rw [h.chart,g.chart,a,b]) t L)

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
