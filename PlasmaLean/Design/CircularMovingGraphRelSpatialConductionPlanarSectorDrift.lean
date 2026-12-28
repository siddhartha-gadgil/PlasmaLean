/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMagnetic

/-! # Moment law for the normal conduction of a planar realization -/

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


variable {g : Densities}

def normalGenerator (e L : ℝ) (angle : Fin 6 → ℝ → ℝ) (H : ℝ → Space) (g : Densities)
    (i : Fin 6) (z : ℝ × ℝ) :=
  integralTest (Kinetic.action e (Line.electric H (Kinetic.current e L g) z)
    (Line.magnetic H (Kinetic.current e L g) z) (fun i p => angle i ‖p‖)
    (place i (normalSpeed L i))) (cellsOf L g z)

theorem normalGenerator_eq (v : PhaseBox C g) (s : Pulse.Sample.Singular L angle)
    (i : Fin 6) (e : ℝ) (J : ℝ → Space) (z : ℝ × ℝ) :
    normalGenerator e L angle J g i z =
      charges e i * moment g L i
        (normalResponse (masses i) (Line.electric J (Kinetic.current e L g) z)
          (Line.magnetic J (Kinetic.current e L g) z)) z +
        moment g L i (scatter angle i (normalSpeed L i)) z := by
  let E := Line.electric J (Kinetic.current e L g) z
  let B := Line.magnetic J (Kinetic.current e L g) z
  have u := normalResponse_cont (masses_pos i) E B
  have w := moment_int v i z
    (u.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) L))
  have b := moment_int v i z (scatter_int (normalSpeed_smooth L i) i s)
  rw [normalGenerator,action_place,cell_moment v,moment,moment,← integral_const_mul]
  erw [← integral_add (w.integrable.const_mul (charges e i)) b]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
  simp only [momentumAction,normal_derivative hp,scatter,E,B]
  ring

variable (r : Realization T e M P D Z L d par angle H l r₀)

def normalTerm (i : Fin 6) :=
  Change.drift e L d par (fun i p => angle i ‖p‖)
    (Line.electric H (Kinetic.current e L (linePhase r.b r.g)))
    (Line.magnetic H (Kinetic.current e L (linePhase r.b r.g)))
    (linePhase r.b r.g) (normalInput L i) instrument

theorem normal_law (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) :
    Change.Moment T 0 (Change.state L (linePhase r.b r.g) (normalInput L i) instrument)
      (normalTerm r i) := by
  have zero : Change.start (lineLaunch l r₀ Z) (normalInput L i) instrument = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [normalInput,(round_launch a b Z x).test i (normalSpeed_odd L i),zero_mul]
    rfl
  have v := Change.moment r.pt.le r.endpoint r.solution.bounds (r.solution.fields r.incident)
    r.sing (probe_place i (normalSpeed_smooth L i) (normalSpeed_compact L i))
    instrument.contDiff instrument.hasCompactSupport
  unfold normalInput at zero
  rw [zero] at v
  exact v

theorem normal_state (a : Untouched r) (pulse : T ≤ 10) (i : Fin 6) :
    let g := linePhase r.b r.g
    Change.state L g (normalInput L i) instrument =ᵐ[Planar.slab T]
      (fun z => (Ioo (-z.1) z.1).indicator
        (fun x => integralTest (normalInput L i) (cellsOf L g (z.1,x))) z.2) := by
  intro g
  filter_upwards [Line.slab_interior T,off_characteristics T,a] with z hz m k
  rw [Change.state]
  rcases m.lt_or_gt with j|j
  · rw [indicator_of_mem (show z.2 ∈ Ioo (-z.1) z.1 from abs_lt.mp j),
      (instrument_flat (j.le.trans (hz.2.le.trans pulse))).1,mul_one]
  rw [indicator_of_notMem (show z.2 ∉ Ioo (-z.1) z.1 from fun h => j.not_ge (abs_lt.mpr h).le)]
  by_cases y : |z.2| ≤ 12
  · have f := (k j y).1.test i (normalSpeed_odd L i)
    change integralTest (normalInput L i) (cellsOf L g z) = 0 at f
    rw [f,zero_mul]
  rw [(instrument_off (not_le.mp y)).1,mul_zero]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
