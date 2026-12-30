/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFScale
public import PlasmaLean.Design.CircularMovingGraphWallReviewFCancel
public import PlasmaLean.Design.CircularMovingGraphWallReviewFLocal

/-! # Approximate identities and the commutator envelope -/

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

/-- The profile of a standard approximate identity. Radial symmetry will be
needed only for the assertion about the normal component at the plane. -/
structure Profile (K : Space → ℝ) : Prop where
  regular : ContDiff ℝ ∞ K
  compact : HasCompactSupport K
  nonneg : ∀ x, 0 ≤ K x
  mass : (∫ y, K y) = 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : Space → E} {w K : Space → ℝ} {a : ℝ → Space → F}

theorem strong_of_dominated (m : MemLp u 2 volume) (c : Continuous w)
    (k : HasCompactSupport w) (n : ∀ x, 0 ≤ w x)
    (ma : ∀ t > 0, AEStronglyMeasurable (a t) volume)
    (h : ∀ t > 0, ∀ x, ‖a t x‖ ≤ ∫ y, dilate t w y * ‖u (x-y) - u x‖) :
    Tendsto (fun t => eLpNorm (a t) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  shrinking (w := fun t => dilate t w) m (fun t p =>
    ⟨dilate_cont t c,dilate_compact p k,dilate_nonneg p n,(dilate_mass p w).le⟩)
      (dilate_small k) ma h

variable [NormedSpace ℝ E] [CompleteSpace E]

def Converges (v : ℝ → Space → E) (u : Space → E) : Prop :=
  Tendsto (fun t => eLpNorm (v t - u) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem Profile.converges (a : Profile K) (m : MemLp u 2 volume) :
    Converges (fun t => smooth (dilate t K) u) u := by
  refine strong_of_dominated m a.regular.continuous a.compact a.nonneg ?_ ?_
  · intro t p
    exact (smooth_regular m (dilate_smooth t a.regular) (dilate_compact p a.compact)
      ).continuous.aestronglyMeasurable.sub m.aestronglyMeasurable
  · intro t p
    exact subtract m (dilate_cont t a.regular.continuous) (dilate_compact p a.compact)
      (dilate_nonneg p a.nonneg) ((dilate_mass p _).trans a.mass)

theorem Profile.divergence (a : Profile K) {u : Space → Space} {d : Space → ℝ}
    (m : MemLp u 2 volume) (n : MemLp d 2 volume) (h : Div univ u d) :
    Converges (fun t => fieldDiv (smooth (dilate t K) u)) d := by
  apply (show Tendsto _ _ _ from (a.converges n : Converges _ _)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t p
  rw [h.commutes m n (dilate_smooth t (a.regular.of_le (by simp))) (dilate_compact p a.compact)]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
