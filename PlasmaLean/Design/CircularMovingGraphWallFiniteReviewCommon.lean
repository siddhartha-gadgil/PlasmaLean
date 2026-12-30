/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewLiftBound
public import PlasmaLean.Design.CircularMovingGraphWallFiniteLifts

/-! # The common lift at fourth-order summability and first-order smallness -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {W : Set Space}

/-- We use the uniform C¹ norm of the value and first derivative together. -/
def uniformC1 (V : Space → Space) : ℝ := ⨆ y, ‖V y‖ + ‖fderiv ℝ V y‖

/-- The common lift and its cubic estimate need no smallness in the fourth
moment. The constants are fixed before choosing the heights. -/
theorem Bands.interpolate (a : Bands Ψ i o W) (χ ψ : ℝ → ℝ)
    (w : Window a.first.width χ) (z : Window a.second.width ψ) (r : RegularMove Ψ) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      size 1 f + size 1 g ≤ δ →
      let V := (a.choose χ ψ w z).lift (f,g)
      ∃ Φ, Motion i o Ψ W f g V Φ ∧ HasCompactSupport V ∧
        Size V (uniformC1 V) ∧ uniformC1 V ≤ C * (size 1 f + size 1 g) ∧
        uniformC1 V ^ 3 ≤ C * (size 4 f + size 4 g) * (i.loadHalf f + o.loadHalf g) := by
  obtain ⟨C,pc,h⟩ := (a.choose χ ψ w z).lifted r
  obtain ⟨d,pd,k⟩ := charts
  obtain ⟨δ,pδ,small⟩ := exists_pos_mul_lt pd C
  refine ⟨C,pc,δ,pδ,fun f g hf hg low => ?_⟩
  let V := (a.choose χ ψ w z).lift (f,g)
  obtain ⟨b,c,m,v,l,t,_,s,x,_,cube⟩ := h f g hf hg
  have p : BddAbove (range fun y => ‖V y‖ + ‖fderiv ℝ V y‖) := by
    refine ⟨b,?_⟩
    rintro _ ⟨y,rfl⟩
    exact s y
  have sz : Size V (uniformC1 V) := fun y =>
    ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (le_ciSup p y),
     (le_add_of_nonneg_left (norm_nonneg _)).trans (le_ciSup p y)⟩
  have le : uniformC1 V ≤ b := ciSup_le s
  have u := le.trans x
  obtain ⟨Φ,tΦ⟩ := k (u.trans ((mul_le_mul_of_nonneg_left low pc.le).trans small.le)) c sz v.supp
  have n : 0 ≤ uniformC1 V := (norm_nonneg _).trans (sz 0).1
  exact ⟨Φ,⟨c,v,l,t,tΦ⟩,m,sz,u,(pow_le_pow_left₀ n le 3).trans cube⟩

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
