/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSigned

/-! # First-order electromagnetic energy conservation including the winding -/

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


open RelBackground

theorem coil_cancels :
    ∃ h : MemLp (H ∘ Dilation.back Λ) 2 volume, ∀ t ∈ Icc (0:ℝ) 10,
      let T := (r.run.run 0).u₀
      let Y := forced T (fun s => -r.run.J s) t
      ‖Y + coilState h‖^2 - ‖T + coilState h‖^2 = ‖Y‖^2 - ‖T‖^2 := by
  obtain ⟨E,c,j,_,d⟩ := r.run.raw.balance
  obtain ⟨h,E',c',k,_,d'⟩ := r.run.total
  have e : E =ᵐ[volume.restrict (Icc (0:ℝ) 10)] E' := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact j.trans k.symm
  refine ⟨h,fun t ht => ?_⟩
  have a := Measure.eqOn_of_ae_eq e c c'
    (by rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ) ≠ 10)]) ht
  dsimp only
  linarith only [d t ht,d' t ht,a]

theorem no_work (pl : 0 < Λ) :
    let U := (r.run.run 0).u₀
    Tendsto (fun t => (‖forced U (fun s => -r.run.J s) t‖ ^ 2 - ‖U‖ ^ 2) / t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,p,b⟩ := r.current_energy_bound pl
  exact Prompt.no_work (Prompt.magnetic_parity (r.run.run 0).nominal.2.2.1)
    r.run.whole.timeInt.neg r.source_even p b


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
