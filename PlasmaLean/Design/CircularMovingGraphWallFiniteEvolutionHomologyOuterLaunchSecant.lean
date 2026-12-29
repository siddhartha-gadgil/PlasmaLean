/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchEnergy

/-! # Joint continuity of time difference quotients at launch -/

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

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {x : E} {g : ℝ → E → B}
variable {d : ℝ × Space}


def secant (g : ℝ → E → B) (t : ℝ) (x : E) := dslope (fun t => g t x) 0 t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem secant_mul (g : ℝ → E → B) (t : ℝ) (x : E) :
    t • secant g t x = g t x - g 0 x := by
  simpa only [secant,sub_zero] using sub_smul_dslope (fun t => g t x) 0 t

theorem secant_zero (h : ContDiffAt ℝ 1 (Function.uncurry g) (0,x)) :
    secant g 0 x = fderiv ℝ (Function.uncurry g) (0,x) (1,0) := by
  rw [secant,dslope_same]
  exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
    (l:=Function.uncurry g) ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 x))).deriv

theorem secant_cont (h : ContDiffAt ℝ 1 (Function.uncurry g) (0,x)) :
    ContinuousAt (Function.uncurry (secant g)) (0,x) := by
  let G := Function.uncurry g
  let D := fderiv ℝ G (0,x)
  let l := fun z : ℝ × E => (z,((0:ℝ),z.2))
  have i : Tendsto l (𝓝 (0,x)) (𝓝 ((0,x),(0,x))) :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_snd)).continuousAt
  have k : Tendsto (fun z : ℝ × E => ((0:ℝ),z.2)) (𝓝 (0,x)) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  have m := hasStrictFDerivAt_iff_isLittleO.mp (h.hasStrictFDerivAt
    (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
  have e : ContinuousAt (fun z => fderiv ℝ G z (1,0)) (0,x) :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  rw [ContinuousAt,Function.uncurry_apply_pair,secant_zero h]
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [i.eventually (m.def (half_pos p)),k.eventually (h.eventually (by simp)),
    k.eventually (e.eventually (ball_mem_nhds _ p))] with z s a b
  rcases z with ⟨t,y⟩
  rw [Function.uncurry_apply_pair]
  by_cases r : t = 0
  · subst t
    rw [secant_zero a]
    exact b
  change ‖g t y - g 0 y - D ((t,y) - (0,y))‖ ≤ ε/2 * ‖(t,y) - (0,y)‖ at s
  have j : (t,y) - (0,y) = t • ((1:ℝ),(0:E)) := by ext <;> simp
  rw [j,← secant_mul,map_smul,← smul_sub,norm_smul,Prod.norm_def] at s
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self p)
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr r)).mp
  simpa [mul_comm,D,G] using s

theorem secant_near (h : ContDiffAt ℝ 1 (Function.uncurry g) (0,x)) :
    ∀ᶠ z in 𝓝 ((0:ℝ),x), ContinuousAt (Function.uncurry (secant g)) z := by
  have k : Tendsto (fun z : ℝ × E => ((0:ℝ),z.2)) (𝓝 (0,x)) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  filter_upwards [h.eventually (by simp),k.eventually (h.eventually (by simp))] with z b a
  by_cases i : z.1 = 0
  · rcases z with ⟨t,y⟩
    change t = 0 at i
    subst t
    exact secant_cont b
  have e : ContinuousAt (fun y : ℝ × E => g 0 y.2) z :=
    a.continuousAt.comp (f:=fun y : ℝ × E => ((0:ℝ),y.2))
      (continuous_const.prodMk continuous_snd).continuousAt
  have c : ContinuousAt (fun y : ℝ × E => y.1⁻¹ • (g y.1 y.2 - g 0 y.2)) z :=
    (continuousAt_fst.inv₀ i).smul (b.continuousAt.sub e)
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (isOpen_ne.mem_nhds i)] with y hy
  symm
  exact (congrArg (fun z => y.1⁻¹ • z) (secant_mul g y.1 y.2).symm).trans (inv_smul_smul₀ hy _)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
