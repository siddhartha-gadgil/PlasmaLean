/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarVelocity

/-! # Decomposition of the nonlinear generator on transverse velocity -/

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

variable {g : Densities} {w : Space → ℝ}

theorem cell_moment (v : PhaseBox C g) (L : ℝ) (i : Fin 6) (w : Space → ℝ) (z : ℝ × ℝ) :
    integralTest (place i w) (cellsOf L g z) = moment g L i w z := by
  rw [pair_density v,moment,← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ closedBall (0:Space) L <;> simp [Change.density,hp]

theorem moment_front (v : PhaseBox C g) (i : Fin 6) (h : ℝ)
    (j : IntegrableOn w (closedBall 0 L)) :
    IntegrableOn (moment g L i w) (front h) := by
  have k : IsFiniteMeasure (volume.restrict (front h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact front_finite h⟩
  have d : Integrable (fun y : RayPoint => g i y.1 y.2 * w y.2)
      ((volume.restrict (front h)).prod (volume.restrict (closedBall 0 L))) := by
    have t := (integrable_const (μ:=volume.restrict (front h)) (1:ℝ)).mul_prod j
    simp only [one_mul] at t
    apply t.bdd_mul (v i).1.aestronglyMeasurable (c:=C)
    filter_upwards with y
    rw [Function.uncurry,Real.norm_of_nonneg ((v i).2 y.1 y.2).1]
    exact ((v i).2 y.1 y.2).2
  exact d.integral_prod_left

def generator (e L : ℝ) (angle : Fin 6 → ℝ → ℝ) (H : ℝ → Space) (g : Densities)
    (i : Fin 6) (z : ℝ × ℝ) :=
  integralTest (Kinetic.action e (Line.electric H (Kinetic.current e L g) z)
    (Line.magnetic H (Kinetic.current e L g) z) (fun i p => angle i ‖p‖)
    (place i (testVelocity L i))) (cellsOf L g z)

theorem generator_eq (v : PhaseBox C g) (s : Pulse.Sample.Singular L angle)
    (i : Fin 6) (e : ℝ) (J : ℝ → Space) (z : ℝ × ℝ) :
    generator e L angle J g i z =
      charges e i * (∫ p in closedBall (0:Space) L,
        forceTerm (masses i) J (Kinetic.current e L g) (g i) (z,p)) +
        moment g L i (scatter angle i (testVelocity L i)) z := by
  let E := Line.electric J (Kinetic.current e L g) z
  let B := Line.magnetic J (Kinetic.current e L g) z
  have d := (V_smooth (masses_pos i)).continuous_fderiv (by simp)
  have c := (V_smooth (masses_pos i)).continuous
  have u : Continuous (response (masses i) E B) := by
    unfold response
    simp_rw [← crossBilinear_apply]
    fun_prop
  have w := moment_int v i z
    (u.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) L))
  have b := moment_int v i z (scatter_int (velocity_smooth L i) i s)
  rw [generator,action_place,cell_moment v,moment,moment,← integral_const_mul]
  erw [← integral_add (w.integrable.const_mul (charges e i)) b]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
  simp only [momentumAction,velocity_derivative hp,scatter,E,B]
  ring

variable (r : Realization T e M P D Z L d par angle H l r₀)

theorem generator_front (i : Fin 6) (ph : 0 ≤ h) :
    let g := linePhase r.b r.g
    IntegrableOn (generator e L angle H g i) (front h) ∧
    (∫ z in front h, generator e L angle H g i z) =
      charges e i * (∫ y in fanRegion h L,
        forceTerm (masses i) H (Kinetic.current e L g) (g i) y) +
        (∫ z in front h, moment g L i (scatter angle i (testVelocity L i)) z) := by
  intro g
  obtain ⟨X,Y,step⟩ := r.step
  have b : PhaseBox r.C g := r.solution.bounds.phase
  have t := (cubic b i e L (masses_pos i) ph step).1.integrable
  unfold fanRegion at t
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at t
  have v := moment_front b i h (scatter_int (velocity_smooth L i) i r.sing)
  have u := t.integral_prod_left.const_mul (charges e i)
  rw [show generator e L angle H g i = _ from funext (generator_eq b r.sing i e H)]
  refine ⟨u.add v,?_⟩
  erw [integral_add u v.integrable,integral_const_mul]
  congr 2
  conv_rhs => rw [Measure.volume_eq_prod,fanRegion,← Measure.prod_restrict]
  exact (integral_prod _ t).symm

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
