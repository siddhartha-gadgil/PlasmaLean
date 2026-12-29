/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPeriod
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditMinimum

/-! # Lift-independent flux constraints in all three physical volumes -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- On a moved plasma cell, both the prescribed moments and the entire
admissible physical field class are independent of the lift. -/
structure PlasmaTransfer (D : Set Space) (B : Space → Space) (Φ χ : Space ≃ₜ Space) : Prop where
  region : FixedRegion D Φ χ
  moments : ∀ Y, PlasmaTest (Φ '' D) Y →
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
      (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫)
  admissible : ∀ Y, PlasmaAllowed D Φ B Y ↔ PlasmaAllowed D χ B Y

/-- The vacuum condition tests forms closed throughout a neighbourhood of the closure. -/
structure GapTransfer (D : Set Space) (B : Space → Space) (Φ χ : Space ≃ₜ Space) : Prop where
  region : FixedRegion D Φ χ
  moments : ∀ Y, ClosedTest (closure (Φ '' D)) Y →
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
      (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫)
  admissible : ∀ Y, Allowed D Φ B Y ↔ Allowed D χ B Y

/-- Identical deformed volumes, closed-test periods and admissible field classes. -/
structure Independent (v : TraceVacuum l j A M G F) (H : Space → Space)
    (W : Set Space) (Φ χ : Space ≃ₜ Space) : Prop where
  inner : PlasmaTransfer (core v.R v.z) v.F Φ χ
  middle : PlasmaTransfer (core v.S v.w \ core v.R v.z) v.G Φ χ
  outer : GapTransfer (W \ core v.S v.w) (H+v.correction.Y) Φ χ

/-- No choice of charts in the two interiors is needed to define the flux classes. -/
theorem same_sheets (u : WallData v H μ p q b i o U J D W Ψ C)
    (w : Relative.Small W Φ) (z : Relative.Small W T)
    (ei : EqOn Φ T (range (torusMap v.R v.z)))
    (eo : EqOn Φ T (range (torusMap v.S v.w))) :
    Independent v H W Φ T := by
  have hi := inner_fixed w z ei
  have ho := (inner_fixed w z eo).diff w z ei
  have hg : FixedRegion (W \ core v.S v.w) Φ T :=
    ⟨Relative.gap_same w z eo,fun _ ht _ hx => Relative.gap w z eo hx ht⟩
  have ni := MaterialPath.inner_noThrough v
  have no := MaterialPath.middle_noThrough u
  have sub : core v.S v.w ⊆ W := subset_closure.trans u.gap
  have s := outer_side u
  refine ⟨⟨hi,fun _ => plasma_moments w z hi (inner_side v) ni,
    fun _ => plasma_allowed w z hi (inner_side v) ni⟩,
    ⟨ho,fun _ => plasma_moments w z ho (middle_side u) no,
    fun _ => plasma_allowed w z ho (middle_side u) no⟩,
    ⟨hg,fun _ => Relative.moments w z eo s v.dom.outer v.dom.oo v.dom.co u.wall.cp sub,?_⟩⟩
  intro Y
  exact ⟨Relative.allowed w z eo s v.dom.outer v.dom.oo v.dom.co u.wall.cp sub,
    Relative.allowed z w eo.symm s v.dom.outer v.dom.oo v.dom.co u.wall.cp sub⟩

/-- All small common lifts of the same normal graphs agree on both interfaces. -/
theorem independent (u : WallData v H μ p q b i o U J D W Ψ C)
    (w : Motion i o Ψ W f g V Φ) (z : Motion i o Ψ W f g X T)
    (sv : Size V (1/4)) (sx : Size X (1/4)) :
    Independent v H W Φ T := by
  apply same_sheets u ⟨V,w.map,w.smooth,sv,w.wall.supp⟩ ⟨X,z.map,z.smooth,sx,z.wall.supp⟩
  · rw [← u.first]
    rintro _ ⟨p,rfl⟩
    rw [w.map.chart,z.map.chart,w.inner,z.inner]
  rw [← u.last]
  rintro _ ⟨p,rfl⟩
  rw [w.map.chart,z.map.chart,w.outer,z.outer]

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
