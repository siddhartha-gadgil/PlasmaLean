/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceGradient

/-! # The force borne by one sheet and its support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}


/-- Only values of the two extensions on a fixed collar are used
in the formula for the residual. The compact support condition makes
all convolution identities valid globally. -/
structure Face (b : Surface O) (d g : Space → ℝ) (A B : Space → Space) (p : ℝ) : Prop where
  level : Level b d
  squared : Squared g
  left : ContDiff ℝ 1 A
  right : ContDiff ℝ 1 B
  kl : HasCompactSupport A
  kr : HasCompactSupport B
  balance : ∀ y ∈ frontier O, Contact (gradient d y) (A y) (B y) p
  exact : ∀ y ∈ frontier O, g y = ‖A y-B y‖^2

def force (b : Surface O) (d g : Space → ℝ) (A B : Space → Space) (p r : ℝ) (x : Space) :=
  gradient (term O p r g) x -
    cross (sheetCurrent r (areaMeasure b) (jump d A B) x) (smoothField r (O.piecewise A B) x)

theorem smooth_gradient {f : Space → ℝ} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (s.fderiv_right (by simp))

namespace Face
variable (a : Face b d g A B p)

include a

theorem integrable : Integrable (O.piecewise A B) volume :=
  Integrable.piecewise b.regular.op.measurableSet.nullMeasurableSet
    (a.left.continuous.integrable_of_hasCompactSupport a.kl).integrableOn
    (a.right.continuous.integrable_of_hasCompactSupport a.kr).integrableOn

theorem regular (h : 0 < r) : ContDiff ℝ ∞ (force b d g A B p r) := by
  have i : Integrable (jump d A B) (areaMeasure b) := by
    apply (jump_continuous a.level a.left.continuous a.right.continuous
      ).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro (a.kl.isCompact.union a.kr.isCompact) ?_
    intro x hx
    rw [jump,image_eq_zero_of_notMem_tsupport (fun q => hx (Or.inl q)),
      image_eq_zero_of_notMem_tsupport (fun q => hx (Or.inr q)),sub_zero,
      ← crossBilinear_apply,map_zero]
  have j : ContDiff ℝ ∞ (sheetCurrent r (areaMeasure b) (jump d A B)) :=
    (compact h).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      i.locallyIntegrable (smooth r)
  exact (smooth_gradient (term_smooth b h a.squared)).sub
    ((crossBilinear.contDiff.comp j).clm_apply (smooth_field h a.integrable.locallyIntegrable))

theorem off (h : 0 < r) (k : x ∉ cthickening r (frontier O)) :
    force b d g A B p r x = 0 := by
  have i := mt (@thickening_subset_cthickening Space _ r (frontier O) x) k
  have j : fraction r O x = 0 ∨ fraction r O x = 1 := by
    by_cases n : x ∈ O
    · right
      exact fraction_inside h fun _ q => (Cuts.side k ((dist_comm _ _).trans_le
        (mem_ball.mp q).le)).mpr n
    left
    exact fraction_outside h b.regular.op.measurableSet fun _ q e =>
      n ((Cuts.side k ((dist_comm _ _).trans_le (mem_ball.mp q).le)).mp e)
  rw [force,term_gradient a.level h a.squared,no_current h a.level.support i,
    no_current h a.level.support i]
  rcases j with e | e <;> simp [e,← crossBilinear_apply]

theorem support (h : 0 < r) : HasCompactSupport (force b d g A B p r) := by
  have c : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  exact HasCompactSupport.intro c.cthickening fun _ => a.off h

end Face

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
