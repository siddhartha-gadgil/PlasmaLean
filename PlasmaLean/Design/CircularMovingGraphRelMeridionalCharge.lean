/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalRate

/-! # The absolute passage over a time interval as a function of its centre -/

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
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


theorem rate_meas (he : 0 < ε) (R z u : ℝ) :
    Measurable (Function.uncurry (patchRate r R z u)) := by
  let f (y : Space × ℝ) (x : Space) := observation r y.2 (x+y.1)
  have m : Measurable (Function.uncurry f) := (observation_meas r he).comp
    (show Measurable (fun y : (Space × ℝ) × Space => (y.1.2,y.2+y.1.1)) by fun_prop)
  exact (measurable_const (a := (2*u)⁻¹)).mul
    (m.stronglyMeasurable.integral_prod_right (ν:=volume.restrict (Transit.patch R z u))).measurable

theorem rate_int (he : 0 < ε) (R z : ℝ) {u : ℝ} (p : Space) (pu : 0 < u)
    (a b : ℝ) : IntegrableOn (patchRate r R z u p) (Ioc a b) := by
  refine (integrable_const (rateBound ε par N L R)).mono'
    ((rate_meas r he R z u).of_uncurry_left.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (rate_range r he R z p t pu).1]
  exact (rate_range r he R z p t pu).2

def patchCharge (R z u T : ℝ) (p : Space) :=
  ∫ t in Ioc 0 T, patchRate r R z u p t

theorem patchCharge_eq (R z u T : ℝ) (p : Space) :
    patchCharge r R z u T p = (2*u)⁻¹ * passage r T (Transit.patch R z u) p := by
  rw [patchCharge,passage,← integral_const_mul]
  rfl

theorem patchCharge_meas (he : 0 < ε) (R z u T : ℝ) :
    Measurable (patchCharge r R z u T) :=
  (rate_meas r he R z u).stronglyMeasurable.integral_prod_right.measurable

theorem patchCharge_nonneg (R z T : ℝ) {u : ℝ} (p : Space) (pu : 0 < u) :
    0 ≤ patchCharge r R z u T p :=
  integral_nonneg fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
