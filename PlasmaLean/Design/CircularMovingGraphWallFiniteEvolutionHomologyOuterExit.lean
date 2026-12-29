/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterHomotopy

/-! # First exits and the small part of an arbitrary continuous change -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


/-- Every continuous change contains a nontrivial segment wholly inside
the specified window. This allows reversals and flat starts. -/
theorem before_exit {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) (n : f 1 ≠ 0)
    (p : 0 < δ) :
    ∃ t ∈ Icc (0:ℝ) 1, f t ≠ 0 ∧ ∀ s ∈ Icc (0:ℝ) t, |f s| < δ := by
  let d := min (δ/2) |f 1|
  have pd : 0 < d := lt_min (half_pos p) (abs_pos.mpr n)
  have l : d < δ := (min_le_left _ _).trans_lt (half_lt_self p)
  have f₀ : |f 0| = 0 := by rw [z,abs_zero]
  obtain ⟨t,b,h⟩ := intermediate_value_Icc zero_le_one c.abs.continuousOn
    (show d ∈ Icc |f 0| |f 1| from ⟨f₀.le.trans pd.le,min_le_right _ _⟩)
  let K := Icc (0:ℝ) 1 ∩ {y | |f y| = d}
  have k : IsCompact K := isCompact_Icc.inter_right (isClosed_eq c.abs continuous_const)
  obtain ⟨r,hᵣ,m⟩ := k.exists_isMinOn (show K.Nonempty from ⟨t,b,h⟩) continuousOn_id
  have j : |f r| = d := hᵣ.2
  refine ⟨r,hᵣ.1,abs_pos.mp (j.trans_gt pd),?_⟩
  intro y hy
  by_contra! b
  obtain ⟨x,hx,q⟩ := intermediate_value_Icc hy.1 c.abs.continuousOn
    (show d ∈ Icc |f 0| |f y| from ⟨f₀.le.trans pd.le,l.le.trans b⟩)
  have g : r ≤ x := m (show x ∈ K from
    ⟨⟨hx.1,hx.2.trans (hy.2.trans hᵣ.1.2)⟩,q⟩)
  have eq : y = r := le_antisymm hy.2 (g.trans hx.2)
  rw [eq,j] at b
  exact l.not_ge b

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
