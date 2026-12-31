/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewLoadGap
public import PlasmaLean.Design.CircularMovingGraphWallL2Thinner

/-! # The two reference gaps and wall coercivity with common thresholds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank WallL2
open scoped RealInnerProductSpace ContDiff

/-- Fix the inner collar, scale and first cost before choosing the
annular volume threshold. For every outer configuration satisfying it
and every outer cost and collar, one offset threshold gives both the
second reference gap and the full wall estimate for every positive
offset below it. No further narrowing of either reference face is needed. -/
theorem gaps_all {i : CurvedFace} {l a : ℝ} {N : Set Space}
    (h : Collar i N) (pl : 0 < l) (pa : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {o : CurvedFace} {μ p q : ℝ} {U V D : Set Space},
      ReferenceStack i o l μ p q U V D →
      closure (body o) \ body i ⊆ N → volume.real (middle i o) < ε →
      First i l a (middle i o) ∧
      ∀ b > (0:ℝ), ∀ r > (0:ℝ),
      (∀ x ∈ cthickening r (range (chart o)), 0 < x 0^2 + x 1^2) →
      ∃ a₀ ∈ Ioo (0:ℝ) r, ∃ C > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) a₀,
        (∀ (f g : Label) (P Q R : Space → Space), Square f → Square g →
          Flux (chart i) (chart o) (l • i.X) (l • i.Y) (l • o.Y) (body i) (body o)
            (vessel o s) f g P Q R →
          4 * (a * weightedRow i f f + b * weightedRow o g g) ≤
            WallL2.magnetic (body i) (body o) (vessel o s) P Q R) ∧
        AllTraces i o l (thickening s (closure (core o.R o.z))) C := by
  obtain ⟨M,pm,bounds,_⟩ := strict_weights
  obtain ⟨ε,pe,use⟩ := gaps h pl pa
  obtain ⟨δ,pd,extra⟩ := firstgap h pl (show 0 < 18*(1+M i l) from
    mul_pos (by norm_num) (add_pos one_pos (pm i l)))
  refine ⟨min ε δ,lt_min pe pd,?_⟩
  intro o μ p q U V D ref annulus small
  obtain ⟨first,second⟩ := use ref annulus (lt_min_iff.mp small).1
  have measurable : MeasurableSet (middle i o) :=
    (open_body o).measurableSet.diff isClosed_closure.measurableSet
  have sub : closure (middle i o) ⊆ N :=
    (closure_minimal (show middle i o ⊆ closure (body o) \ body i from
      fun _ hx => ⟨subset_closure hx.1,fun b => hx.2 (subset_closure b)⟩)
      (isClosed_closure.sdiff (open_body i))).trans annulus
  have strong := extra _ measurable sub (lt_min_iff.mp small).2
  refine ⟨first,?_⟩
  intro b pb r pr off
  obtain ⟨w,hw,lower⟩ := second b pb r pr off
  have wall := strong.wall ref pl (pm i l) (pm o l) pr off
  have inc := (self_subset_thickening one_pos (closure (body o))).trans
    (thickening_subset_interior_cthickening 1 _)
  obtain ⟨W,a₀,η,C,ha,eq,u,pη,pC,stable⟩ :=
    wall.buffer ref ref.dom.co.cthickening inc hw.1
  have all := all_traces ref u stable pη pl (bounds i l ref.pi) (bounds o l ref.po)
  exact ⟨a₀,⟨ha.1,ha.2.trans hw.2⟩,C,pC,fun s hs =>
    ⟨lower s ⟨hs.1,hs.2.trans ha.2⟩,all.thinner eq s hs⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap
