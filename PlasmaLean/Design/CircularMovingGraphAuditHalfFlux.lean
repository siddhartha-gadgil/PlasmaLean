/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfExtension

/-! # The uniform half-order estimate for two adjacent regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω₁ Ω₂ : Set Space} {A B C : ℝ} {X Y : Map3}
    {Q₁ Q₂ : Space → Space}

/-- One face, two regions. The surface fields X and Y may have normal
components. The constants for the frame and for the neighborhood enter
separately. No boundary regularity of Q₁ or Q₂ is assumed. -/
theorem halfflux (g : Geometry i A) (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (ex : Extension i N C) (frame : BoundedFrame U V B) (h : Square f)
    (cx : Continuous X) (cy : Continuous Y)
    (px : Projects i X U) (py : Projects i Y V)
    (a : Balance i N Ω₁ f X Q₁ (-1)) (b : Balance i N Ω₂ f Y Q₂ 1) :
    Estimate f (C₀ A B * C^2 * (bulk Ω₁ Q₁ + bulk Ω₂ Q₂) + C₀ A B * weightedRow i f f) := by
  have x := ex.price op sub h cx frame.cu.continuous a px
  have y := ex.price op sub h cy frame.cv.continuous b py
  have p := mul_nonneg (sq_nonneg C) (add_nonneg (bulk_nonneg Ω₁ Q₁) (bulk_nonneg Ω₂ Q₂))
  rw [mul_assoc]
  exact physical g h p (priced h (g.control frame) x y (by linarith) p)

/-- Quantifier order for a fixed reference face. The frame-only constant is
chosen before the neighborhood and the two volume regions. The extension
constant is chosen from geometry alone, ahead of data on either side. -/
theorem both (i : CurvedFace) (B : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (U V : Plane → Plane) (f : Label) (m : ℝ),
        BoundedFrame U V B → Square f → Hypothesis i f U V m →
        Estimate f (C₀ * (m^2 + weightedRow i f f))) ∧
      ∀ N : Set Space, IsOpen N → range i.toTestFace.map ⊆ N →
      ∃ C : ℝ, 0 < C ∧ Extension i N C ∧
        ∀ (Ω₁ Ω₂ : Set Space) (Q₁ Q₂ : Space → Space) (X Y : Map3)
          (U V : Plane → Plane) (f : Label),
          BoundedFrame U V B → Square f → Continuous X → Continuous Y →
          Projects i X U → Projects i Y V →
          Balance i N Ω₁ f X Q₁ (-1) → Balance i N Ω₂ f Y Q₂ 1 →
          Estimate f (C₀ * C^2 * (bulk Ω₁ Q₁ + bulk Ω₂ Q₂) + C₀ * weightedRow i f f) := by
  obtain ⟨A,g⟩ := geometry i
  refine ⟨C₀ A B,C₀_pos g B,?_,?_⟩
  · intro U V f m u h pair
    rw [mul_add]
    exact (half g u h pair).2
  intro N op sub
  obtain ⟨C,pc,ex⟩ := extension op sub
  exact ⟨C,pc,ex,fun _ _ _ _ _ _ _ _ _ => halfflux g op sub ex⟩

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
