/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptInteraction
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptMinimum

/-! # The three first-order magnetic readings at a fixed winding -/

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
/-- The cross term with the initial field pays for both positive
squares in the release signal. The pressure ordering ensures each is
nonzero, even when the experiment supplies no trace cap. -/
theorem cross_transfer (he : 0 < ε) (large : 1 ≤ Λ)
    (pm : 0 < μ) (dp : p₂ < p₁) (p : 0 < p₂) :
    let D := Dilation.back (SI.light*Λ) ⁻¹' W
    let k := Distributed.jouleUnit * Prompt.coefficient v H Λ
    0 < k ∧
    Tendsto (fun t => (∫ z in D, ⟪r.system.B 0 z,r.system.B t z - r.system.B 0 z⟫) /
      permeability ε / t) (𝓝[>] 0) (𝓝 (-(2*k))) := by
  intro D k
  have pl := one_pos.trans_le large
  refine ⟨mul_pos Distributed.jouleUnit_pos (Prompt.coefficient_pos wall pm dp p pl),?_⟩
  have h := (r.energy_transfer wall he large).1.sub (r.first_wave_si wall he large).2
  rw [show - (Distributed.jouleUnit * Prompt.coefficient v H Λ) - _ = -(2*k)
    from show -k - k = -(2*k) by ring] at h
  apply h.congr'
  filter_upwards [early_support wall pl] with t ht
  dsimp only [D]
  rw [r.magnetic_cross wall ht.1]
  ring


end MeteredRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
