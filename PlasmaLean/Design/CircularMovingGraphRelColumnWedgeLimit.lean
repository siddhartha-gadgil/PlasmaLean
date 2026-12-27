/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeLaw

/-! # Limits of the wedge probe and its differentiated tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h : ℝ}

namespace Setup
variable (s : Setup r i α R)

theorem value_limit (ε : ℝ) (x : ℝ × ℝ) (p : Space) :
    Tendsto (fun h => s.zeta ε h (x,p)) (𝓝[>] 0) (𝓝 (s.zeta ε 0 (x,p))) := by
  have j : Continuous (fun E : Space => Compensated.test ε s.cut.H E p) := by
    unfold Compensated.test Compensated.g
    fun_prop
  simp only [zeta,blur_zero]
  exact (j.tendsto _).comp ((blur_uniform s.lip).tendsto_at x)

theorem lap_limit (ε : ℝ) (x : ℝ × ℝ) (p : Space) :
    Tendsto (fun h => AngleTest.lap (fun y => s.zeta ε h (x,y)) p) (𝓝[>] 0)
      (𝓝 (AngleTest.lap (fun y => s.zeta ε 0 (x,y)) p)) := by
  have j : Continuous (fun E : Space => AngleTest.lap (Compensated.test ε s.cut.H E) p) := by
    simp_rw [lap_test]
    unfold Compensated.g
    fun_prop
  simp only [zeta,blur_zero,probe_at]
  exact (j.tendsto _).comp ((blur_uniform s.lip).tendsto_at x)

private theorem gradient_cont (ε : ℝ) {p : Space} (m : 0 < ‖p‖) :
    Continuous (fun E : Space => fderiv ℝ (Compensated.test ε s.cut.H E) p) := by
  let G (z : Space × Space) := Compensated.test ε s.cut.H z.1 z.2
  have d (E : Space) : ContDiffAt ℝ ∞ G (E,p) := by
    have n : ContDiffAt ℝ ∞ (fun z : Space × Space => ‖z.2‖) (E,p) :=
      contDiffAt_snd.norm ℝ (norm_pos_iff.mp m)
    have a : ContDiffAt ℝ ∞ (fun z : Space × Space => w ε ‖z.2‖) (E,p) :=
      (contDiffAt_const.add (n.pow 2)).inv (show ε^2+‖p‖^2 ≠ 0 by positivity)
    exact a.mul (contDiffAt_const.add (g_smooth s.cut.regular ε E m))
  have e (E : Space) : fderiv ℝ (Compensated.test ε s.cut.H E) p =
      (fderiv ℝ G (E,p)).comp (ContinuousLinearMap.inr ℝ Space Space) :=
    (((d E).differentiableAt (by simp)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_right E p)).fderiv
  simp_rw [e]
  apply continuous_iff_continuousAt.mpr
  intro E
  have t : ContinuousAt (fun y : Space => fderiv ℝ G (y,p)) E :=
    ((d E).continuousAt_fderiv (by simp)).comp (f:=fun y : Space => (y,p))
      (by fun_prop)
  exact t.clm_comp continuousAt_const

theorem grad_limit (ε : ℝ) (x : ℝ × ℝ) {p : Space} (m : 0 < ‖p‖) :
    Tendsto (fun h => fderiv ℝ (fun y => s.zeta ε h (x,y)) p)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fun y => s.zeta ε 0 (x,y)) p)) := by
  simp only [zeta,blur_zero,probe_at]
  exact ((s.gradient_cont ε m).tendsto _).comp ((blur_uniform s.lip).tendsto_at x)

end Setup

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
