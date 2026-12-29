/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptCurrent
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptBound

/-! # Equal energy slopes in the actual nonlinear Maxwell pulse -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)

include wall in
/-- At any sufficiently large but fixed dilation, both initial energy
slopes of this nonlinear solution are determined entirely by the launch.
No continuity in the energy norm is required of the current. -/
theorem first_wave (large : 1 ≤ Λ) :
    let T := (r.run.run 0).u₀
    let Y := forced T (fun t => -r.run.J t)
    Tendsto (fun t => ‖Prompt.electric (Y t)‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 (Prompt.coefficient v H Λ)) ∧
    Tendsto (fun t => ‖Prompt.induction (Y t) - Prompt.induction T‖ ^ 2 / 2 / t)
      (𝓝[>] 0) (𝓝 (Prompt.coefficient v H Λ)) := by
  let T := (r.run.run 0).u₀
  have a := (r.run.run 0).nominal.2.2.1
  obtain ⟨Z,p,e⟩ := r.current_energy_bound (one_pos.trans_le large)
  have j := Prompt.perturbation (V:=forced T (fun t => -r.run.J t))
    (Prompt.magnetic_parity a) (Prompt.scaled_deficit wall large a) p
      (Prompt.bound T r.run.whole.timeInt.neg e)
  have l := j.1.div_const 2
  have h := j.2.div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l h
  exact ⟨l.congr' (Eventually.of_forall fun _ => div_right_comm ..),
    h.congr' (Eventually.of_forall fun _ => div_right_comm ..)⟩

end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
