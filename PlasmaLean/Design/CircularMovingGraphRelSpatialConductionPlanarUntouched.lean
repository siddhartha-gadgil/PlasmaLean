/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarRound

/-! # No transverse impulse in an untouched exterior state -/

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

theorem response_odd (i : Fin 6) {B : Space} (b : B 2 = 0) (p : Space) :
    response (masses i) 0 B (Perturb.flip 2 p) = -response (masses i) 0 B p := by
  rw [response_eq (masses_pos i) _ _ _ rfl b,response_eq (masses_pos i) _ _ _ rfl b]
  simp [V,Collision.H,Perturb.flip_apply,neg_div]

theorem scatter_odd (angle : Fin 6 → ℝ → ℝ) (i : Fin 6) (L : ℝ) (p : Space) :
    scatter angle i (testVelocity L i) (halfTurn p) =
      -scatter angle i (testVelocity L i) p := by
  simp only [scatter,LinearIsometryEquiv.norm_map,
    odd_lap (velocity_smooth L i) (velocity_odd L i),mul_neg]

theorem Round.flux {u : Cell} (a : Round u) (i : Fin 6) (L : ℝ) :
    integralTest (fun y => Kinetic.velocity y 2 * place i (testVelocity L i) y) u = 0 := by
  rw [Change.mul_place]
  apply a.test i (R':=halfTurn)
  intro p
  simp only [Kinetic.velocity,turn_normal,velocity_odd,mul_neg]

theorem generator_zero {g : Densities} (v : PhaseBox C g)
    (law : Pulse.Sample.Singular L angle) (i : Fin 6)
    (a : Round (cellsOf L g z))
    (E : Line.electric H (Kinetic.current e L g) z = 0)
    (B : Line.magnetic H (Kinetic.current e L g) z 2 = 0) :
    generator e L angle H g i z = 0 := by
  have f := a.test i (response_odd i B)
  have s := a.test i (scatter_odd angle i L)
  rw [cell_moment v] at f s
  rw [generator_eq v law,s,add_zero]
  apply mul_eq_zero_of_right
  simp only [forceTerm,E]
  exact f

def instrument : ContDiffBump (0:ℝ) := ⟨11,12,by norm_num,by norm_num⟩

theorem instrument_flat {x : ℝ} (a : |x| ≤ 10) :
    instrument x = 1 ∧ deriv instrument x = 0 := by
  have m : x ∈ ball (0:ℝ) instrument.rIn := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs]
    exact a.trans_lt (by norm_num [instrument])
  have k := instrument.eventuallyEq_one_of_mem_ball m
  exact ⟨k.eq_of_nhds,by rw [k.deriv_eq]; simp⟩

theorem instrument_off {x : ℝ} (a : 12 < |x|) :
    instrument x = 0 ∧ deriv instrument x = 0 := by
  have k : (instrument : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds a)] with y hy
    exact instrument.zero_of_le_dist (by simpa [instrument] using (show 12 ≤ |y| from hy.le))
  exact ⟨k.eq_of_nhds,by rw [k.deriv_eq]; simp⟩

variable (r : Realization T e M P D Z L d par angle H l r₀)

def input (L : ℝ) (i : Fin 6) := place i (testVelocity L i)

def speedTerm (i : Fin 6) :=
  Change.drift e L d par (fun i p => angle i ‖p‖)
    (Line.electric H (Kinetic.current e L (linePhase r.b r.g)))
    (Line.magnetic H (Kinetic.current e L (linePhase r.b r.g)))
    (linePhase r.b r.g) (input L i) instrument

theorem speed_law (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) :
    Change.Moment T 0 (Change.state L (linePhase r.b r.g) (input L i) instrument)
      (speedTerm r i) := by
  have zero : Change.start (lineLaunch l r₀ Z) (input L i) instrument = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [input,(round_launch a b Z x).test i (velocity_odd L i),zero_mul]
    rfl
  have v := Change.moment r.pt.le r.endpoint r.solution.bounds (r.solution.fields r.incident)
    r.sing (probe_place i (velocity_smooth L i) (velocity_compact L i))
    instrument.contDiff instrument.hasCompactSupport
  unfold input at zero
  rw [zero] at v
  exact v

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
