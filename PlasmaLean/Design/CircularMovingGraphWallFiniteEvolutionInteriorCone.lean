/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeFlux

/-! # Finite speed from a local energy inequality -/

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

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

variable {K : Set Space} {t T c L R ε : ℝ} {a x : Space}
    {E : ℝ → Space → ℝ} {V : ℝ → Space → Space}

/-- The hypotheses refer only to a spacetime cylinder. The growth
coefficient need not have either sign. -/
structure Estimate (K : Set Space) (E : ℝ → Space → ℝ) (V : ℝ → Space → Space)
    (T c L : ℝ) : Prop where
  speed : 0 ≤ c
  smooth : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry E) (t,x)
  flux : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ContDiffAt ℝ 1 (V t) x
  nonneg : ∀ t ∈ Icc 0 T, ∀ x ∈ K, 0 ≤ E t x
  bound : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖V t x‖ ≤ c * E t x
  growth : ∀ t ∈ Icc 0 T, ∀ x ∈ K, dt E t x + fieldDiv (V t) x ≤ L * E t x

theorem weight_zero (pc : 0 ≤ c) (pt : 0 ≤ t) (hx : x ∉ closedBall a R) :
    coneWeight ε c R a t x = 0 := by
  apply coneWeight_eq_zero_of_le
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  exact (le_of_not_ge hx).trans (le_add_of_nonneg_right (mul_nonneg pc pt))

/-- The weighted extension is C¹ even if the unweighted field is
neither continuous nor bounded off the closed initial ball. -/
theorem weighted_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Space → Y} (pc : 0 ≤ c) (pt : 0 ≤ t) (h : ε ≠ 0)
    (f : ∀ x ∈ closedBall a R, ContDiffAt ℝ 1 g x) :
    ContDiff ℝ 1 (fun x => coneWeight ε c R a t x • g x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases m : x ∈ closedBall a R
  · have b : ContDiff ℝ 1 (coneWeight ε c R a t) :=
      (weight_smooth h c R a).comp (contDiff_const.prodMk contDiff_id)
    exact b.contDiffAt.smul (f _ m)
  exact (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq (by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds m] with y hy
    rw [weight_zero pc pt hy,zero_smul])

/-- Vanishing data on a ball force vanishing throughout its open
forward cone. No growth bounds are imposed beyond that ball. -/
theorem Estimate.propagate (s : Estimate K E V T c L)
    (sub : closedBall a R ⊆ K) (zero : EqOn (E 0) 0 (closedBall a R))
    (ht : t ∈ Icc 0 T) (hx : ‖x-a‖ + c*t < R) : E t x = 0 := by
  let ε := (R - (‖x-a‖ + c*t)) / 2
  have h : 0 < ε := half_pos (sub_pos.mpr hx)
  let W := coneWeight ε c R a
  have w : 0 < W t x := by
    apply coneWeight_pos_iff.mpr
    have l := smoothRadius_le_norm_sub_add_abs ε a x
    rw [abs_of_pos h] at l
    dsimp [ε] at l
    linarith
  have q : W t x * E t x = 0 := by
    refine vanishing (E := fun s y => W s y * E s y) (V := fun s y => W s y • V s y)
      (L := L) (isCompact_closedBall a R) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht x
    · intro y hy
      simp [zero hy]
    · intro u hu y hy
      exact (weight_smooth h.ne' c R a).contDiffAt.mul (s.smooth u hu y (sub hy))
    · intro u hu
      exact weighted_smooth s.speed hu.1 h.ne' (fun y hy => s.flux u hu y (sub hy))
    · intro u hu y hy
      simp [W,weight_zero s.speed hu.1 hy]
    · intro u hu y hy
      exact flux_bound h.ne' R a (s.smooth u hu y (sub hy)) (s.flux u hu y (sub hy))
        (s.bound u hu y (sub hy)) (s.growth u hu y (sub hy))
    · intro u hu
      have d (y) (hy : y ∈ closedBall a R) : ContDiffAt ℝ 1 (E u) y :=
        (s.smooth u hu y (sub hy)).comp y (contDiffAt_const.prodMk contDiffAt_id)
      exact (weighted_smooth s.speed hu.1 h.ne' d).continuous
    · intro u hu y hy
      simp [W,weight_zero s.speed hu.1 hy]
    intro u hu y hy
    exact mul_nonneg (coneWeight_nonneg u y) (s.nonneg u hu y (sub hy))
  exact (mul_eq_zero.mp q).resolve_left w.ne'

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
