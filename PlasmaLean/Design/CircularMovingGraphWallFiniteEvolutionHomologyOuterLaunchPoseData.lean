/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetrySecond

/-! # Arbitrary instantaneous affine isometries relative to a uniform drift -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Pose

open Triple Symmetry

abbrev Frame := (Space →L[ℝ] Space) × Space

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}


def act (P : Frame) (x : Space) : Space := P.1 x + P.2

def shifted (Q : ℝ → Space ≃ₜ Space) (w : Space) (t : ℝ) (x : Space) :=
  Q t x - t • w

structure Fits (D : Set Space) (Q : ℝ → Space ≃ₜ Space) (w : Space)
    (t : ℝ) (P : Frame) : Prop where
  iso : Isometry (act P)
  shape : act P '' D = shifted Q w t '' D

structure Fixed (D : Set Space) (P : Frame) : Prop where
  iso : Isometry (act P)
  shape : act P '' D = D

theorem act_continuous : Continuous (Function.uncurry act) := by
  change Continuous (fun q : Frame × Space => q.1.1 q.2 + q.1.2)
  exact (continuous_fst.fst.clm_apply continuous_snd).add continuous_fst.snd

theorem act_limit {X : ℕ → Space} (h : Tendsto C atTop (𝓝 P)) (a : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => act (C i) (X i)) atTop (𝓝 (act P x)) :=
  act_continuous.continuousAt.tendsto.comp (h.prodMk_nhds a)

theorem shifted_limit {X : ℕ → Space} (c : Regular Q) (e : Q 0 = Homeomorph.refl _)
    (h : Tendsto r atTop (𝓝 0)) (a : Tendsto X atTop (𝓝 x)) (w : Space) :
    Tendsto (fun i => shifted Q w (r i) (X i)) atTop (𝓝 x) := by
  have d : Continuous (Function.uncurry (shifted Q w)) :=
    c.continuous.sub (continuous_fst.smul continuous_const)
  have l : Function.uncurry (shifted Q w) ((0:ℝ),x) = x := by simp [shifted,e]
  exact l ▸ d.continuousAt.tendsto.comp (h.prodMk_nhds a)

theorem represent {R : Space ≃ₜ Space} (i : Isometry R)
    (g : Q t '' D = R '' D) (w : Space) : ∃ P, Fits D Q w t P := by
  obtain ⟨L,h⟩ := orthogonal i
  let P : Frame := (L.toContinuousLinearEquiv.toContinuousLinearMap,R 0 - t • w)
  have b (x : Space) : act P x = R x - t • w := by
    change L x + (R 0 - t • w) = _
    have j := h x 0
    rw [sub_zero] at j
    rw [j]
    abel
  refine ⟨P,⟨Isometry.of_dist_eq (fun x y => ?_),?_⟩⟩
  · rw [b,b,dist_sub_right,i.dist_eq]
  have j := congrArg (fun s => (fun y => y - t • w) '' s) g.symm
  simp only [image_image] at j
  exact (EqOn.image_eq (show EqOn (act P) (fun x => R x - t • w) D from
    fun x _ => b x)).trans j

theorem iso_equiv (i : Isometry (act P)) : Function.Bijective (act P) := by
  have q : Function.Injective P.1.toLinearMap := by
    intro x y h
    exact i.injective (congrArg (· + P.2) h)
  have m := LinearMap.injective_iff_surjective.mp q
  refine ⟨i.injective,fun x => ?_⟩
  obtain ⟨y,h⟩ := m (x-P.2)
  exact ⟨y,(congrArg (·+P.2) h).trans (sub_add_cancel x P.2)⟩

theorem iso_norm (i : Isometry (act P)) (x : Space) : ‖P.1 x‖ = ‖x‖ := by
  have h := i.dist_eq x 0
  simpa [act,dist_eq_norm] using h

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
