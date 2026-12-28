/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarVersion

/-! # Recovery of measured charge inventories at fixed device scale -/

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
open Conduction.Transit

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


def meteredAmount (T : ℝ) (J : Set Space) (p : Space) :=
  ∫ t in Ioc 0 T, ∫ x in J, carriers (r.cells t (x+p))

theorem amount_approximation (ten : T < 10) (compact : IsCompact J) (p : Space) :
    Tendsto (fun k => amount T L J p (r.run.run (r.run.z k)).f)
      atTop (𝓝 (meteredAmount r T J p)) := by
  let A := stockCeiling s L
  let G k (t : ℝ) (x : Space) := alignedStock r k (WithLp.toLp 2 (t,x+p))
  have m (k) : Measurable (Function.uncurry (G k)) :=
    (stock_meas (L:=L) (Y:=fun i => aligned (fun n => (r.run.run n).time)
      r.run.Y (fun _ => 0) r.run.z i k)
      (fun i => r.run.sample.observations.joint i k)).comp
        (show Measurable (fun y : ℝ × Space => WithLp.toLp 2 (y.1,y.2+p)) by fun_prop)
  have fin : IntegrableOn (fun _ : Space => A) J := integrableOn_const compact.measure_ne_top
  have shift := (measurePreserving_add_right volume p).quasiMeasurePreserving
  have eq : (fun k => amount T L J p (r.run.run (r.run.z k)).f) =ᶠ[atTop]
      fun k => ∫ t in Ioc 0 T, ∫ x in J, G k t x := stock_version r ten p
  refine Tendsto.congr' eq.symm ?_
  refine tendsto_integral_of_dominated_convergence
    (F := fun k t => ∫ x in J, G k t x)
    (f := fun t => ∫ x in J, carriers (r.cells t (x+p)))
    (fun _ => ∫ _ in J, A)
    (fun k => (m k).stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
    (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [stock_observation r ten] with t h
    exact norm_integral_le_of_norm_le fin (ae_restrict_of_ae
      ((shift.ae h).mono (fun _ e => e.1 k)))
  filter_upwards [stock_observation r ten] with t h
  have a := shift.ae h
  exact tendsto_integral_of_dominated_convergence (fun _ => A)
    (fun k => (m k).of_uncurry_left.aestronglyMeasurable)
    fin (fun k => ae_restrict_of_ae (a.mono fun _ e => e.1 k))
    (ae_restrict_of_ae (a.mono fun _ e => e.2))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
