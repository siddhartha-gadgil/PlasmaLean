/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorRealize

/-! # The time-dependent material flow as a spacetime ODE -/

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

namespace Interior.Clock

variable {U : ℝ × Space → Space} {L : NNReal}

def driver (U : ℝ × Space → Space) (p : ℝ × Space) : ℝ × Space := (1,U p)

theorem lipschitz (c : ContDiff ℝ 2 U) (k : HasCompactSupport U) :
    ∃ L, LipschitzWith L (driver U) := by
  obtain ⟨L,h⟩ := c.lipschitzWith_of_hasCompactSupport k (by norm_num)
  have l : LipschitzWith 0 (fun _ : ℝ × Space => (1:ℝ)) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  exact ⟨_,l.prodMk h⟩

variable (a : LipschitzWith L (driver U))

def run (p : ℝ × Space) (t : ℝ) := ODE.globalSolution (driver U) a p t

theorem smooth (c : ContDiff ℝ 2 U) : ContDiff ℝ 2 (Function.uncurry (run a)) := by
  have d : ContDiff ℝ 2 (driver U) := contDiff_const.prodMk c
  have k := ODE.contDiff_globalSolution (n := 1) (driver U) a (by norm_num; exact d)
  norm_num at k
  exact k

theorem time (p : ℝ × Space) (t : ℝ) : (run a p t).1 = p.1 + t := by
  have b : ∀ s : ℝ, HasDerivAt (fun r => (run a p r).1) 1 s :=
    fun s => (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s
      (ODE.hasDerivAt_globalSolution _ a p s)
  have e := equal_of_stationary (z:=fun r => (run a p r).1 - r) convex_univ
    (mem_univ t) (mem_univ 0) (fun r _ => by
      simpa only [Pi.sub_def,sub_self] using (b r).sub (hasDerivAt_id' r))
  have m : run a p 0 = p := ODE.globalSolution_zero _ a p
  rw [m,sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

theorem spatial_rate (x : Space) (t : ℝ) :
    HasDerivAt (fun r => (run a (0,x) r).2) (U (t,(run a (0,x) t).2)) t := by
  have q : HasDerivAt (fun r => (run a (0,x) r).2) (U (run a (0,x) t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt t
      (ODE.hasDerivAt_globalSolution _ a (0,x) t)
  have b : run a (0,x) t = (t,(run a (0,x) t).2) :=
    Prod.ext ((time a (0,x) t).trans (zero_add t)) rfl
  exact (congrArg U b) ▸ q

theorem reverse (t : ℝ) (x : Space) :
    (run a (t,(run a (0,x) t).2) (-t)).2 = x := by
  have b : (t,(run a (0,x) t).2) = run a (0,x) t :=
    Prod.ext ((time a (0,x) t).trans (zero_add t)).symm rfl
  rw [b]
  unfold run
  rw [← ODE.globalSolution_add,add_neg_cancel,ODE.globalSolution_zero]

theorem forward (t : ℝ) (x : Space) :
    (run a (0,(run a (t,x) (-t)).2) t).2 = x := by
  have b : (0,(run a (t,x) (-t)).2) = run a (t,x) (-t) :=
    Prod.ext ((time a (t,x) (-t)).trans (add_neg_cancel t)).symm rfl
  rw [b]
  unfold run
  rw [← ODE.globalSolution_add,neg_add_cancel,ODE.globalSolution_zero]

end Interior.Clock

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
