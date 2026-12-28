/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarLocal
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxExpanding
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterGap

/-! # Passage from normalized kinetic crossing to the measured SI integral -/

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


def absoluteMeter (T : ℝ) (J : Set Space) (p : Space) :=
  ∫ t in Ioc 0 T, ∫ x in J, |density r t (x+p) 1|

theorem passage_eq (he : 0 < ε) (T : ℝ) (J : Set Space) (p : Space) :
    passage r T J p = ε * electricUnit ε * absoluteMeter r T J p := by
  unfold passage observation absoluteMeter
  simp only [density_restore r he,Spatial.back,inv_smul_smul₀ light_pos.ne',PiLp.smul_apply,
    smul_eq_mul,abs_mul,abs_of_pos he,abs_of_pos (electric_pos he),integral_const_mul]

theorem across_limit (ten : T ≤ 10) (c : IsCompact J) (p : Space) :
    Tendsto (fun n => across T (chargeUnit ε) L J p (r.run.run (r.run.z n)).f)
      atTop (𝓝 (absoluteMeter r T J p)) := by
  let v : Space := EuclideanSpace.single 1 1
  have e (x : Space) : ⟪x,v⟫ = x 1 := by simp [v]
  have l := gap_approximation r ten c p v 0 (B := 0) measurable_const
    ⟨0,fun _ _ _ => by simp⟩
  simpa only [across,Flux.absolute,absoluteMeter,projectedGap,meteredGap,e,Pi.zero_apply,PiLp.zero_apply,sub_zero] using l

theorem si_carrier (he : 0 < ε) :
    ε * electricUnit ε * |chargeUnit ε| = carrierSI := by
  rw [abs_of_pos (charge_pos he)]
  have h := physical_charge he 0
  simpa [charges,carrierSI] using h
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
