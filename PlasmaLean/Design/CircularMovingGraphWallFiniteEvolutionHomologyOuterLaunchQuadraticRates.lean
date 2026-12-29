/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticModes

/-! # Recovering regular rates locally from a non-vanishing component -/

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

namespace Quadratic

variable {f : ℝ → ℝ} {P D : ℝ → Plane → ℝ} {z : Plane}


theorem Twice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (c : ContDiffAt ℝ 2 g 0) :
    Two g (g 0) (deriv g 0) (deriv (deriv g) 0) := by
  have p : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := c.fderiv_right (by norm_num)
  have l : ContDiffAt ℝ 1 (deriv g) 0 := p.clm_apply (contDiffAt_const (c:=(1:ℝ)))
  exact ⟨rfl,(c.eventually (by simp)).mono fun _ a => a.differentiableAt (by norm_num),
    rfl,(l.differentiableAt (by norm_num)).hasDerivAt⟩

private theorem step {n : ℕ∞ω} (a : ContDiff ℝ (n+1) (Function.uncurry D)) :
    ContDiff ℝ n (fun y : ℝ × Plane => deriv (fun t => D t y.2) y.1) := by
  have g : (fun y : ℝ × Plane => deriv (fun t => D t y.2) y.1) =
      fun y => fderiv ℝ (Function.uncurry D) y (1,0) := by
    ext1 y
    have d : HasDerivAt (fun t : ℝ => (t,y.2)) ((1,0):ℝ × Plane) y.1 :=
      (hasDerivAt_id' y.1).prodMk (hasDerivAt_const y.1 _)
    exact ((a.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y.1 d).deriv
  rw [g]
  exact (a.fderiv_right le_rfl).clm_apply contDiff_const

theorem rates_smooth (a : ContDiff ℝ 5 (Function.uncurry D)) :
    ContDiff ℝ 3 (firstRate D) ∧ ContDiff ℝ 3 (secondRate D) := by
  let d := fun t z => deriv (fun s => D s z) t
  have i : ContDiff ℝ 4 (Function.uncurry d) := step (n:=4) a
  exact ⟨(i.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id),
    (step (n:=3) i).comp (contDiff_const.prodMk contDiff_id)⟩

theorem extract_rates (c : ContDiff ℝ 5 (Function.uncurry D)) (n : D 0 z ≠ 0)
    (p : ∀ y, ContDiffAt ℝ 2 (fun t => P t y) 0) (a : ContDiff ℝ 3 (P 0))
    (h : ContDiff ℝ 3 (firstRate (fun t y => D t y * P t y)) ∧
      ContDiff ℝ 3 (secondRate (fun t y => D t y * P t y))) :
    ContDiffAt ℝ 3 (firstRate P) z ∧ ContDiffAt ℝ 3 (secondRate P) z := by
  let Y := fun t y => D t y * P t y
  obtain ⟨d,f⟩ := rates_smooth c
  have v : ContDiff ℝ 3 (D 0) := (c.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have y (w) : Two (fun t => Y t w) (D 0 w * P 0 w)
      (firstRate D w * P 0 w + D 0 w * firstRate P w)
      (secondRate D w * P 0 w + firstRate D w * firstRate P w +
        (firstRate D w * firstRate P w + D 0 w * secondRate P w)) := by
    have k : ContDiff ℝ 2 (fun t => D t w) :=
      (c.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    exact (Twice k.contDiffAt).mul (Twice (p w))
  have b : ∀ᶠ w in 𝓝 z, D 0 w ≠ 0 := v.continuous.continuousAt.eventually_ne n
  have i : ContDiffAt ℝ 3 (firstRate P) z := by
    apply ((h.1.sub (d.mul a)).contDiffAt.div v.contDiffAt n).congr_of_eventuallyEq
    filter_upwards [b] with w r
    change _ = (firstRate Y w - firstRate D w * P 0 w)/D 0 w
    rw [eq_div_iff r,(show firstRate Y w = _ from (y w).slope)]
    ring
  refine ⟨i,?_⟩
  apply (((h.2.sub (f.mul a)).contDiffAt.sub
    ((contDiffAt_const (c:=(2:ℝ))).mul (d.contDiffAt.mul i))).div
      v.contDiffAt n).congr_of_eventuallyEq
  filter_upwards [b] with w r
  change _ = (secondRate Y w - secondRate D w * P 0 w -
    2 * (firstRate D w * firstRate P w))/D 0 w
  rw [eq_div_iff r,(show secondRate Y w = _ from (y w).twice.deriv)]
  ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
