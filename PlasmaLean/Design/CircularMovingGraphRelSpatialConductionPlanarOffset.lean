/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarExcess

/-! # Smooth product tests for the linearly transported normal offset -/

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

/-- Pull back the position along a free ray of normal speed v. -/
def offset (v : ℝ) (z : ℝ × ℝ) := z.2 - v*z.1

def xTest (h : ℝ) (z : ℝ × ℝ) := z.2 * test h z
def tTest (h : ℝ) (z : ℝ × ℝ) := z.1 * test h z

theorem x_smooth (h : ℝ) : ContDiff ℝ 1 (xTest h) :=
  contDiff_snd.mul ((smooth h).of_le (by simp))

theorem t_smooth (h : ℝ) : ContDiff ℝ 1 (tTest h) :=
  contDiff_fst.mul ((smooth h).of_le (by simp))

theorem offset_limit (ph : 0 < h) (pz : 0 ≤ z.1) (hv : |v| ≤ 1)
    (hz : weight h v z ≠ 0) : |offset v z| ≤ 8*h := by
  obtain ⟨a,b,_⟩ := support ph pz (fun y => hz (weight_zero y v))
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg pz]
  nlinarith [mul_le_of_le_one_left pz hv]

theorem x_limit (ph : 0 < h) (pz : 0 ≤ z.1) :
    |xTest h z| ≤ 4*h * test h z := by
  by_cases a : test h z = 0
  · simp [xTest,a]
  rw [xTest,abs_mul,abs_of_nonneg (nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (support ph pz a).2.1.le (nonneg _ _)

theorem t_limit (ph : 0 < h) (pz : 0 ≤ z.1) :
    |tTest h z| ≤ 4*h * test h z := by
  by_cases a : test h z = 0
  · simp [tTest,a]
  rw [tTest,abs_mul,abs_of_nonneg (nonneg _ _),abs_of_nonneg pz]
  exact mul_le_mul_of_nonneg_right (support ph pz a).1.le (nonneg _ _)

def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := deriv (fun x => f (z.1,x)) z.2
def ds (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := deriv (fun s => f (s,z.2)) z.1

theorem directional {f : ℝ × ℝ → ℝ} (c : ContDiff ℝ 1 f) (z : ℝ × ℝ) (v : ℝ) :
    ds f z + v * dx f z = fderiv ℝ f z (1,v) := by
  have df := (c.differentiable one_ne_zero z).hasFDerivAt
  have q : ds f z = fderiv ℝ f z (1,0) :=
    (df.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have x : dx f z = fderiv ℝ f z (0,1) :=
    (df.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv
  rw [q,x,← smul_eq_mul,← map_smul,← map_add]
  simp

/-- The two separable product tests produce the transported offset
without differentiating any discontinuous particle density. -/
theorem transport_offset (h v : ℝ) (z : ℝ × ℝ) :
    -(ds (xTest h) z + v*dx (xTest h) z) +
      v * (ds (tTest h) z + v*dx (tTest h) z) =
      weight h v z * offset v z := by
  have d := ((smooth h).differentiable (by simp) z).hasFDerivAt
  rw [directional (x_smooth h),directional (t_smooth h)]
  unfold xTest tTest
  erw [(hasFDerivAt_snd.mul d).fderiv,(hasFDerivAt_fst.mul d).fderiv]
  simp [weight,offset]
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
