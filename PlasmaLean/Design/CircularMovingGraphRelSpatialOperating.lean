/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialInitial
public import PlasmaLean.Design.CircularMovingGraphRelOperationMicroscopic

/-! # One pressure-matched winding for the stable launch and measured kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial
open Rel.Kernel

/-- A common wall, preparation and finite winding for magnetic launch,
fixed-wall stability, and the ten-second operational measurements. -/
def OperatingWall (a : Preparation) (b : ℝ) : CoilRequirement :=
  fun v H => CompleteWall a pulsePermeability b v H ∧
    ∃ i o U V D W Ψ C, ∃ d : WallData v H pulsePermeability 512696.52288 461426.870592 b
      i o U V D W Ψ C,
    PlasmaBeta pulsePermeability 512696.52288 461426.870592 v H ∧ WallLinear.Dynamic d ∧
    (∀ f g X Y, PlasmaMotion i o Ψ f g X Y → ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      ∃ T Φ, WallPath.PhysicalVariation v H i o W Ψ pulsePermeability
        512696.52288 461426.870592 f g X Y T Φ) ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9),
      Reacting x y pulsePermeability v H ∧
      (∀ R, 0 ≤ R → SI.KineticTest x y (core v.R v.z) (core v.S v.w) W R) ∧
      ∀ ε : ℝ, 0 < ε → LaunchJumps x y ε v H ∧ OperatingPulse v H x y ε W

theorem operating_wall {b : ℝ} (w : CompleteWall a pulsePermeability b v H) :
    OperatingWall a b v H := by
  obtain ⟨i,o,U,V,D,W,Ψ,C,d,p,q,r,k⟩ := w.1.1
  obtain ⟨c₀,bd⟩ := w.2.2.2.2.1
  refine ⟨w,i,o,U,V,D,W,Ψ,C,d,p,q,r,fun {_} x y =>
    ⟨(k x y).1,(k x y).2,fun ε he => ⟨launch_jumps he (k x y).1,?_⟩⟩⟩
  exact (w.2.2.2.2.2 x y (chargeUnit ε)).operating d bd w.2.2.1.measurable he
    ((k x y).2 (SI.light*13) (mul_nonneg light_pos.le (by norm_num)))
    (microscopic d w.2.2.1 x y _)

/-- The permeability supplied to the equilibrium converts pascal pressures
to normalized magnetic energy. The readout uses the SI fields and metres. -/
theorem coil_operating (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily pulsePermeability 512696.52288 461426.870592 τ (OperatingWall a b) := by
  obtain ⟨a,ha,k,w⟩ := coil_full pulsePermeability τ b pulsePermeability_pos pt pb
  exact ⟨a,ha,k,w.mono (fun _ _ r => operating_wall r)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
