/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFarBound
public import PlasmaLean.Design.CircularWallOutwardCost
public import PlasmaLean.Design.CircularWallInnerControl

/-! # The plasma annulus and its moving outer trace -/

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

open PhaseData

def middleDomain (j i : CurvedFace) := core i.R i.z \ core j.R j.z

def massAt (i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) :=
  i.mass (i.density (i.normalSpeed Φ))

structure AnnulusMotion (j i : CurvedFace) (Φ : ℝ → Space ≃ₜ Space) (L E : ℝ) : Prop where
  path : SmoothPath Φ
  pos : 0 < L
  reg : RegionField (middleDomain j i) (L • j.Y)
  field : j.Y = i.X
  bound : normalizeCost L (magneticCost Φ (L • j.Y) (middleDomain j i)) ≤ E
  flux : ∀ A, ClosedTest (closure (middleDomain j i)) A →
    (∫ x in middleDomain j i, inner ℝ (deriv (fun t => fieldPath Φ (L • j.Y) t x) 0) (A x)) =
      j.response Φ L A - i.innerResponse Φ L A

theorem massAt_nonneg (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ) :
    0 ≤ massAt i Φ :=
  faceCost_nonneg (((Complex.continuous_ofReal.comp (jac_cont i.toClockFace)).mul
    (i.speed_continuous m)).mul i.speed_form.continuous)

theorem AnnulusMotion.nonneg {j i : CurvedFace} {Φ : ℝ → Space ≃ₜ Space} {L E : ℝ}
    (m : AnnulusMotion j i Φ L E) : 0 ≤ E := by
  apply le_trans _ m.bound
  unfold normalizeCost magneticCost
  positivity

end Persist

end PlasmaLean.Circular.Construction.Flow
