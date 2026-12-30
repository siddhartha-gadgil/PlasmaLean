/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFInterior
public import PlasmaLean.Design.CircularMovingGraphWallReviewFNormal
public import PlasmaLean.Design.CircularMovingGraphWallReviewFFull

/-! # The half-space Friedrichs extension theorem -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {L : ℝ≥0} {b u q : Space → Space} {d K : Space → ℝ}

theorem Along.reflect (r : Along H b u q) (h : Tangent L b)
    (mu : MemLp u 2 (volume.restrict H)) (mq : MemLp q 2 (volume.restrict H)) :
    Along univ (flip b) (flip u) (flip q) := by
  intro φ c k _
  rw [setIntegral_univ]
  apply pair_zero
  · refine Eq.trans ?_ (r.across h mu mq φ c k)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
    simp only [flux,flip_in hx,inner_div b hx]
  · let ψ := φ ∘ mirror
    have z := r.across h mu mq ψ (c.comp mirror.contDiff) (k.comp_homeomorph mirror.toHomeomorph)
    have j := mirror.toContinuousLinearEquiv.integral_comp_comm
      (μ := volume.restrict H) (flux b u q ψ)
    rw [z,map_zero] at j
    refine Eq.trans ?_ j
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
    change _ = mirror (flux b u q ψ x)
    simp only [flux,flip_out hx,outer_div b hx,map_add,map_smul,ψ,mirror_chain,
      Function.comp_apply]

/-- The data needed for a global approximation, including the divergence
and transport identities in the whole-space weak sense. -/
structure Whole (b u q : Space → Space) (d : Space → ℝ) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzWith L b
  support : HasCompactSupport b
  value : MemLp u 2 volume
  divergence : MemLp d 2 volume
  transport : MemLp q 2 volume
  div : Div univ u d
  along : Along univ b u q

theorem Whole.converges (h : Whole b u q d) (a : Profile K) :
    Converges (fun t => smooth (dilate t K) u) u ∧
    Converges (fun t => fieldDiv (smooth (dilate t K) u)) d ∧
    Converges (fun t => advect b (smooth (dilate t K) u)) q :=
  a.whole h.lip.choose_spec h.value h.divergence h.transport h.div h.along

/-- Reflection on a closed half-space. The support condition is imposed
only there. The field below the face is never read. -/
theorem Tangent.half (h : Tangent L b) {B : Set Space} (k : IsCompact B)
    (supp : ∀ x ∈ Hbar, b x ≠ 0 → x ∈ B)
    (mu : MemLp u 2 (volume.restrict H)) (md : MemLp d 2 (volume.restrict H))
    (mq : MemLp q 2 (volume.restrict H)) (z : Div H u d) (r : Along H b u q)
    (symm : ∀ x y : Space, ‖x‖ = ‖y‖ → K x = K y) :
    Whole (flip b) (flip u) (flip q) (even d) ∧
      ∀ (t : ℝ) (x : Space), x 2 = 0 → smooth (dilate t K) (flip u) x 2 = 0 :=
  ⟨⟨⟨_,h.lipschitz⟩,flip_compact k supp,flip_mem mu,even_mem md,flip_mem mq,
    z.reflect,r.reflect h mu mq⟩,fun t _ p => smooth_normal symm u t p⟩

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
