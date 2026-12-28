/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarScatter

/-! # A compact odd probe for the physical transverse velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

def capBump (L : ℝ) : ContDiffBump (0:Space) :=
  ⟨|L|+1,|L|+2,by positivity,by linarith⟩

def testVelocity (L : ℝ) (i : Fin 6) (p : Space) :=
  (capBump L p * capBump L (halfTurn p)) * V (masses i) p 1

theorem velocity_smooth (L : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (testVelocity L i) :=
  ((capBump L).contDiff.mul ((capBump L).contDiff.comp halfTurn.contDiff)).mul ((contDiff_piLp 2).mp (V_smooth (masses_pos i)) 1)

theorem velocity_compact (L : ℝ) (i : Fin 6) : HasCompactSupport (testVelocity L i) :=
  (capBump L).hasCompactSupport.mul_right.mul_right

theorem velocity_odd (L : ℝ) (i : Fin 6) (p : Space) :
    testVelocity L i (halfTurn p) = -testVelocity L i p := by
  have k : halfTurn (halfTurn p) = p := by
    ext i
    fin_cases i <;> simp [halfTurn,Perturb.flip_apply]
  rw [testVelocity,testVelocity,k,turn_transverse,mul_neg,mul_comm (capBump L (halfTurn p))]

theorem velocity_local {p : Space} (hp : p ∈ closedBall 0 L) (i : Fin 6) :
    testVelocity L i =ᶠ[𝓝 p] (fun x => V (masses i) x 1) := by
  have h : p ∈ ball (0:Space) (capBump L).rIn := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt ((mem_closedBall_zero_iff.mp hp).trans (le_abs_self _))
      (lt_add_one _)
  filter_upwards [isOpen_ball.mem_nhds h] with q hq
  have hr : halfTurn q ∈ ball (0:Space) (capBump L).rIn := by simpa using hq
  rw [testVelocity,(capBump L).one_of_mem_closedBall (ball_subset_closedBall hq),
    (capBump L).one_of_mem_closedBall (ball_subset_closedBall hr),one_mul,one_mul]

theorem velocity_derivative {p : Space} (hp : p ∈ closedBall 0 L) (i : Fin 6)
    (E B : Space) (e : ℝ) :
    fderiv ℝ (testVelocity L i) p (Change.force e E B i p) =
      charges e i * response (masses i) E B p := by
  let G := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 => ℝ) 1
  have v := ((V_smooth (masses_pos i)).differentiable (by simp) p).hasFDerivAt
  rw [(velocity_local hp i).fderiv_eq]
  change fderiv ℝ (G ∘ V (masses i)) p _ = _
  rw [(G.hasFDerivAt.comp p v).fderiv]
  simp [Change.force,ContinuousLinearMap.comp_apply,G,response,mul_add]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
