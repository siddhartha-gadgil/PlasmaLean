/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetDevice

/-! # Four spatial derivatives of the actual Cauchy solutions -/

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

namespace Drift

open Hyperbolic Interior

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {f : Profile ι} {T C t : ℝ}

theorem grid_regular (g : Limit.Family A f T C) (ht : |t| < T)
    (i : ι) (w : Limit.Word) (n : ℕ) (h : n + w.length ≤ 4) :
    ContDiff ℝ n (g.value i w t) := by
  induction n generalizing w with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (g.value_cts i (w := w) (by omega) ht x).comp (f := fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id)
  | succ n ih =>
    have z := g.spatial i (w := w) (by omega) ht
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (z x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (g.value i w t) = g.grad i w t from funext fun x => (z x).fderiv]
    unfold Limit.Family.grad Limit.gradient
    exact ContDiff.sum fun j _ => (ih (j::w) (by simp; omega)).smul contDiff_const

theorem grid_four (g : Limit.Family A f T C) (ht : |t| < T) :
    ContDiff ℝ 4 (g.solution t) :=
  contDiff_pi.mpr fun i => grid_regular g ht i [] 4 (by simp)

/-- The common branch carries genuine spatial derivatives of order
four. The jet notation below only records their coordinates. -/
theorem wellposed_four (a : Symmetric A ν) (R : ℝ) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ U : Sublevel ν R → ℝ → Profile ι,
      (∀ f, Solves A f.val T (U f) ∧ UniformJets (U f) T C) ∧ ContinuousJets U T ∧
      ∀ f t, |t| < T → ContDiff ℝ 4 (U f t) := by
  obtain ⟨T,p,C,q,⟨g⟩⟩ := a.uniform_step.common a.toLocalized R
  exact ⟨T,p,C,q,fun f => (g f).solution,
    fun f => ⟨(g f).solves a.toLocalized,(g f).uniform⟩,
    Batch.continuous g a continuous_subtypeVal,
    fun f _ h => grid_four (g f) h⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
