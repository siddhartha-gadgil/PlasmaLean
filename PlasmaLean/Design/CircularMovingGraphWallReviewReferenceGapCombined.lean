/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapVessel

/-! # Both reference gaps with the paper’s quantifier order and constants -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

/-- Choose the volume threshold using only the first sheet, the common
field scale, the first collar and the first cost. Choose the vessel threshold
only after the outer configuration, its collar and its cost have been fixed.
No Diophantine exponent or regularity of either height is required. -/
theorem gaps {i : CurvedFace} {l a : ℝ} {N : Set Space}
    (h : Collar i N) (pl : 0 < l) (pa : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {o : CurvedFace} {μ p q : ℝ} {U V D : Set Space},
      ReferenceStack i o l μ p q U V D →
      closure (body o) \ body i ⊆ N → volume.real (middle i o) < ε →
      First i l a (middle i o) ∧
      ∀ b > (0:ℝ), ∀ r > (0:ℝ),
      (∀ x ∈ cthickening r (range (chart o)), 0 < x 0^2 + x 1^2) →
      ∃ a₀ ∈ Ioo (0:ℝ) r, ∀ s ∈ Ioo (0:ℝ) a₀, ∀ (f g : Label) (P Q R : Space → Space),
      Square f → Square g →
      Flux (chart i) (chart o) (l • i.X) (l • i.Y) (l • o.Y) (body i) (body o)
        (vessel o s) f g P Q R →
      4 * (a * weightedRow i f f + b * weightedRow o g g) ≤
        WallL2.magnetic (body i) (body o) (vessel o s) P Q R := by
  obtain ⟨ε,pe,e⟩ := firstgap h pl pa
  refine ⟨ε,pe,?_⟩
  intro o μ p q U V D z n d
  have m : MeasurableSet (middle i o) := (open_body o).measurableSet.diff
    isClosed_closure.measurableSet
  have inc : closure (middle i o) ⊆ N :=
    (closure_minimal (show middle i o ⊆ closure (body o) \ body i from
      fun _ hx => ⟨subset_closure hx.1,fun b => hx.2 (subset_closure b)⟩)
      (isClosed_closure.sdiff (open_body i))).trans n
  have first := e _ m inc d
  exact ⟨first,fun _ pb _ pr off => secondgap z pl pa pb first pr off⟩

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
