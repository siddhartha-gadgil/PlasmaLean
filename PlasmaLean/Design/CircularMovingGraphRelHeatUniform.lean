/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatBalance

/-! # An isolated distributed store chosen before selecting the trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- Positive prescribed heat capacity per unit volume, independent of
geometry, momentum cutoff, selected trajectory and scale. -/
theorem provision_pos (P : Parameters) {Δ : ℝ} (pd : 0 < Δ) : 0 < provision P Δ := by
  have h : 0 < Sensors.limit P := (by norm_num : (0:ℝ) < 200).trans_le (Sensors.limit_ge P)
  unfold provision ceiling Fusion.keV
  positivity

/-- The installed capacity is finite and grows at most like vessel volume. -/
theorem capacity_bound (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (sep : WallSeparated v W Λ) (pl : 0 < Λ) {C : ℝ} (pc : 0 < C) :
    Integrable (capacity (wallSourceRegion v Λ) C) ∧
    (∫ z, capacity (wallSourceRegion v Λ) C z) ≤ (SI.light*Λ)^3 * volume.real W * C := by
  have d : wallSourceRegion v Λ ⊆ Dilation.back (SI.light*Λ) ⁻¹' W := by
    intro z hz
    by_contra n
    have h := sep z hz z n
    rw [dist_self] at h
    exact (mul_pos light_pos (by norm_num : (0:ℝ) < 10)).asymm h
  have p := mul_pos light_pos pl
  have j : volume (Dilation.back (SI.light*Λ) ⁻¹' W) < ⊤ :=
    (measure_mono subset_closure).trans_lt (Dilation.scale_compact p wall.wall.cp).measure_lt_top
  have k := region_compact (v:=v) pl
  refine ⟨(integrable_indicator_iff k.measurableSet).mpr
    (integrableOn_const k.measure_lt_top.ne),?_⟩
  rw [capacity,integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul,
    ← Dilation.volume_scale p wall.wall.op.measurableSet]
  exact mul_le_mul_of_nonneg_right (measureReal_mono d j.ne) pc.le

/-- A common compact installation suffices for every realized trajectory
at each large size. It can take the controller alone, or both channels if
photons are captured at emission. These are alternative ideal capture models.
Neither supplies interception hardware, heat transport, nor a reset cycle. -/
theorem uniform (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) (P : Parameters)
    {Δ : ℝ} (pd : 0 < Δ) :
    ∀ᶠ Λ : ℝ in atTop, let D := wallSourceRegion v Λ
      let M := provision P Δ
      WallSeparated v W Λ ∧ Integrable (capacity D M) ∧
      (∫ z, capacity D M z) ≤ (SI.light*Λ)^3 * volume.real W * M ∧
      ∀ r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol,
        ∀ q, q = controller a.p P r.cells ∨ q = cooling a.p P r.cells →
          Source D (ceiling P) q ∧ Passive D q M Δ (temperature D q M) := by
  filter_upwards [eventually_gt_atTop 0,wall.separated] with Λ pl sep
  obtain ⟨i,k⟩ := capacity_bound wall sep pl (provision_pos P pd)
  refine ⟨sep,i,k,?_⟩
  intro r q h
  have d : Source (wallSourceRegion v Λ) (ceiling P) q := by
    rcases h with rfl|rfl
    · exact (channels r pl).2
    exact source r pl
  exact ⟨d,install d pd⟩

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
