/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionDetector

/-! # A persistent signal forces a uniform positive-volume threshold -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {W : Set Space} {M : ℝ} {g : Space → ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space} {f : Space → ℝ}

/-- On a bounded family of slices a detector gap cannot be carried by
arbitrarily small amplitudes or an arbitrarily small part of its support. -/
theorem signal_volume (mw : MeasurableSet W) (m : 0 ≤ M)
    (c : Continuous g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    {d : ℝ} (p : 0 < d) :
    ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ f : Space → ℝ, Measurable f →
      (∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) → d < ‖∫ x, g x * f x‖ →
      ENNReal.ofReal V ≤ volume {x | x ∈ tsupport g ∧ η < ‖f x‖} := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuous c
  have q := (norm_nonneg _).trans (h 0)
  let B := 1 + C*M
  have pb : 0 < B := by unfold B; positivity
  let N := ∫ x, ‖g x‖
  have n : 0 ≤ N := integral_nonneg fun x => norm_nonneg _
  let η := (d/2)/(N+1)
  have pe : 0 < η := by unfold η; positivity
  have v : N * η ≤ d/2 := by
    have y : η * (N+1) = d/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨η,(d/2)/B,pe,by positivity,?_⟩
  intro f mf b r
  let A := {x | x ∈ tsupport g ∧ η < ‖f x‖}
  have ma : MeasurableSet A :=
    (isClosed_tsupport g).measurableSet.inter (measurableSet_lt measurable_const mf.norm)
  have fin : volume A < ⊤ :=
    lt_of_le_of_lt (measure_mono (show A ⊆ tsupport g from fun _ a => a.1))
      (IsCompact.measure_lt_top k)
  have i := (c.norm.integrable_of_hasCompactSupport (μ:=volume) k.norm).mul_const η
  have j : Integrable (A.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff ma).mpr (integrableOn_const fin.ne)
  have z : ‖∫ x, g x * f x‖ ≤ ∫ x, ‖g x‖ * η + A.indicator (fun _ => B) x := by
    apply norm_integral_le_of_norm_le (i.add j)
    filter_upwards [(ae_restrict_iff' mw).mp b] with x hx
    rw [norm_mul,Pi.add_apply]
    by_cases a : x ∈ A
    · rw [indicator_of_mem a]
      have y := mul_le_mul (h x) (hx (s a.1)) (norm_nonneg _) q
      have e := mul_nonneg (norm_nonneg (g x)) pe.le
      unfold B
      linarith
    rw [indicator_of_notMem a,add_zero]
    by_cases e : x ∈ tsupport g
    · exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun l => a ⟨e,l⟩)) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport e]
  rw [integral_add i j,integral_mul_const,integral_indicator ma,setIntegral_const,smul_eq_mul] at z
  apply ENNReal.ofReal_le_of_le_toReal
  rw [div_le_iff₀ pb]
  change d/2 ≤ volume.real A * B
  change _ ≤ N*η + volume.real A*B at z
  linarith only [v,z,r]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
