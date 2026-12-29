/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptVessel

/-! # The material current acts on the electric part alone -/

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

open MaxwellGroup Column
open scoped RealInnerProductSpace
namespace MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


open Kirchhoff

theorem source_even :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), reverse (-r.run.J t) = -r.run.J t := by
  filter_upwards [r.run.whole.current] with t e
  rw [map_neg,neg_inj]
  apply Lp.ext
  filter_upwards [reverse_ae (r.run.J t),e] with z i j
  rw [i,j,sourceMoment,← parity.integral_comp_comm
    (Discrepancy.Exterior.flow_int masses_pos _ _)]
  apply integral_congr_ae
  filter_upwards with y
  have s (a : ℝ) (w : Fiber) : parity (a • w) = a • parity w :=
    map_smul (parity.restrictScalars ℝ) a w
  rw [s,Species.weight,s]
  have f (v : Space) : parity (Species.electric v) = Species.electric v := by
    ext l
    fin_cases l <;> simp [Species.electric,parity]
  rw [f]


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
