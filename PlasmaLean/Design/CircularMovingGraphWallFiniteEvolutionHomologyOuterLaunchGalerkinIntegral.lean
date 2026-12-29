/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticInterval

/-! # Differentiating the bulk action with continuously observed test gradients -/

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

namespace Galerkin

open Quadratic



/-- The observation map may contain first derivatives of C¹ tests.
We differentiate only in the finite-dimensional parameters. -/
theorem param_integral {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω K : Set Space} (k : IsCompact K) (m : MeasurableSet Ω) (s : Ω ⊆ K)
    {w : Space → Y} (c : Continuous w) {f : E → Y → ℝ}
    (h : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry f) (0,w x)) :
    ContDiffAt ℝ 1 (fun p => ∫ x in Ω, f p (w x)) 0 := by
  let A := {q : E × Space | ContDiffAt ℝ 1 (Function.uncurry f) (q.1,w q.2)}
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr fun q x =>
    (continuous_fst.prodMk (c.comp continuous_snd)).continuousAt.eventually
      (ContDiffAt.eventually x (by simp))
  have sub : {(0:E)} ×ˢ K ⊆ A := by
    rintro ⟨p,x⟩ ⟨rfl : p = 0,hx⟩
    exact h _ hx
  obtain ⟨U,V,u,_,b,d,r⟩ := generalized_tube_lemma isCompact_singleton k op sub
  obtain ⟨δ,p,g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.mem_nhds (b (mem_singleton _)))
  let D := closedBall (0:E) δ
  let B := ball (0:E) δ
  let F := fun a x => f a (w x)
  let L := fun a x => (fderiv ℝ (Function.uncurry f) (a,w x)).comp
    (ContinuousLinearMap.inl ℝ E Y)
  have i (a : E) (ha : a ∈ D) (x) (hx : x ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry f) (a,w x) := r (show (a,x) ∈ U ×ˢ V from ⟨g ha,d hx⟩)
  have j (a : E) (ha : a ∈ B) : ContinuousOn (F a) K :=
    fun x hx => ((i a (ball_subset_closedBall ha) x hx).continuousAt.comp (f:=fun t => (a,w t))
      (continuous_const.prodMk c).continuousAt).continuousWithinAt
  have l : ContinuousOn (Function.uncurry L) (D ×ˢ K) := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    have z : ContinuousAt (fun p : E × Space => (p.1,w p.2)) (a,x) :=
      (continuous_fst.prodMk (c.comp continuous_snd)).continuousAt
    exact (((i a ha x hx).continuousAt_fderiv one_ne_zero).comp
      (f:=fun p : E × Space => (p.1,w p.2)) z
      |>.clm_comp continuousAt_const).continuousWithinAt
  have q (a) (ha : a ∈ B) : ContinuousOn (L a) K :=
    l.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ball_subset_closedBall ha,hx⟩)
  have cp : IsCompact (D ×ˢ K) := (isCompact_closedBall _ _).prod k
  obtain ⟨C,t⟩ := cp.exists_bound_of_continuousOn l
  have z : ∀ᵐ x ∂volume.restrict Ω, x ∈ K := (ae_restrict_mem m).mono fun _ hx => s hx
  have v : IntegrableOn (fun _ : Space => C) Ω := (continuousOn_const.integrableOn_compact k).mono_set s
  have deriv (a) (ha : a ∈ B) :
      HasFDerivAt (fun p => ∫ x in Ω, F p x) (∫ x in Ω, L a x) a := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=L)
      (isOpen_ball.mem_nhds ha) ?_ (((j a ha).integrableOn_compact k).mono_set s)
      (((q a ha).mono s).aestronglyMeasurable m) ?_ v ?_
    · filter_upwards [isOpen_ball.mem_nhds ha] with y hy
      exact ((j y hy).mono s).aestronglyMeasurable m
    · exact z.mono fun x hx y hy => t (y,x) ⟨ball_subset_closedBall hy,hx⟩
    exact z.mono fun x hx y hy =>
      ((i y (ball_subset_closedBall hy) x hx).differentiableAt one_ne_zero).hasFDerivAt.comp
        (f:=fun z => (z,w x)) (g:=Function.uncurry f) y (hasFDerivAt_prodMk_left (𝕜:=ℝ) y (w x))
  have smooth : ContDiffOn ℝ 1 (fun p => ∫ x in Ω, F p x) B := by
    rw [show (1:ℕ∞ω) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun a ha => (deriv a ha).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    apply ContinuousOn.congr (f:=fun p => ∫ x in Ω, L p x)
    · intro a ha
      apply ContinuousAt.continuousWithinAt
      refine continuousAt_of_dominated (F:=L) ?_ ?_ v ?_
      · filter_upwards [isOpen_ball.mem_nhds ha] with y hy
        exact ((q y hy).mono s).aestronglyMeasurable m
      · filter_upwards [isOpen_ball.mem_nhds ha] with y hy
        exact z.mono fun x hx => t (y,x) ⟨ball_subset_closedBall hy,hx⟩
      filter_upwards [z] with x hx
      exact (l.comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun y => (y,x)) B (D ×ˢ K) from
          fun _ hy => ⟨ball_subset_closedBall hy,hx⟩)).continuousAt (isOpen_ball.mem_nhds ha)
    exact fun a ha => (deriv a ha).fderiv
  exact smooth.contDiffAt (ball_mem_nhds _ p)

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
