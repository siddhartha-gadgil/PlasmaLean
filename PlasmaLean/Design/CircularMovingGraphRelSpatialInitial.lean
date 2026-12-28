/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialLaunch

/-! # Identification of the actual SI launch fields in the full wall region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

theorem MeteredRun.initial (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    ∀ᵐ z ∂volume, Dilation.back (SI.light*Λ) z ∈ W →
      r.system.E 0 z = 0 ∧ r.system.B 0 z =
        magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) z) := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [r.certified.fields 0 (by constructor <;> norm_num),
    m.ae (r.run.run 0).nominal.2.2.1] with z f b hw
  specialize f hw
  dsimp only at f
  rw [MaxwellGroup.initial,b,Function.comp_apply,CompleteRun.scale_back,
    RelBackground.read_magnetic, RelBackground.read_electric, Pi.sub_apply,
    sub_add_cancel,smul_zero] at f
  exact f

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
