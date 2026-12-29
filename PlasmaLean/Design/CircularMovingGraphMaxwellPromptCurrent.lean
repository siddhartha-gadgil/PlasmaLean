/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCoefficient
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterBounds
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseField

/-! # The actual current in the pulse has a bounded energy norm -/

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

/-- Uniform in time at a fixed winding. -/
theorem current_energy_bound (pl : 0 < Λ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ‖-r.run.J t‖ ≤ C₀ := by
  obtain ⟨d,h⟩ := (collar_compact v pl 13).isBounded.subset_ball 0
  let A := CapLocal.ceiling (charges (chargeUnit ε)) (P.A+10*N) L
  let T := Current.bound 0 d A
  refine ⟨‖T‖,norm_nonneg _,?_⟩
  filter_upwards [r.current_support,r.run.whole.current,
    r.traces.slices] with t e m g
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [e,m,g,Lp.coeFn_neg (r.run.J t),show ⇑T =ᵐ[volume]
    (ball (0:Space) d).indicator (fun _ => |A|+1) from indicatorConstLp_coeFn] with x b j z n f
  by_cases i : x ∈ ball (0:Space) d
  · rw [f,indicator_of_mem i,n,Pi.neg_apply,j,norm_neg,Real.norm_of_nonneg (by positivity)]
    have a := Conduction.PlanarResponse.Opening.cell_ceiling (r.traces.box t x) (r.traces.support t x) (chargeUnit ε)
    rw [z] at a
    exact a.trans ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
  rw [b (fun w => i (h w)),norm_zero]
  exact norm_nonneg _

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
