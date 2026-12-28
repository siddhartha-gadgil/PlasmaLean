/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeBudget

/-! # Normalized bounds and the cost of the wrong-side set -/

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

variable {D A : Set Space} {M R E η l : ℝ} {g : Space → ℝ} {V : Space → Space}

/-- The uniform flux bound local to a detector suffices, even if the
changed variables have taken us outside the global vessel. -/
theorem detector_bound (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (mv : Measurable V) (b : ∀ᵐ x ∂volume, x ∈ tsupport g → ‖V x‖ ≤ M) :
    Integrable (fun x => fderiv ℝ g x (V x)) ∧
      ‖∫ x, fderiv ℝ g x (V x)‖ ≤ ∫ x, ‖fderiv ℝ g x‖ * M := by
  have dc := c.continuous_fderiv (by simp)
  have i := (dc.norm.integrable_of_hasCompactSupport (μ:=volume) (k.fderiv ℝ).norm).mul_const M
  have v : ∀ᵐ x ∂volume, ‖fderiv ℝ g x (V x)‖ ≤ ‖fderiv ℝ g x‖ * M := by
    filter_upwards [b] with x h
    by_cases d : x ∈ tsupport g
    · exact ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h d) (norm_nonneg _))
    simp [fderiv_of_notMem_tsupport ℝ d]
  exact ⟨i.mono'
    (show Measurable (fun x => fderiv ℝ g x (V x)) by fun_prop).aestronglyMeasurable v,
    norm_integral_le_of_norm_le i v⟩

/-- The normalized deficit splits into the exterior trace error and
the bounded contribution of the set where the tangent side is wrong. -/
theorem detector_loss (d : IsCompact D) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (mv : Measurable V) (b : ∀ᵐ x ∂volume, x ∈ tsupport g → ‖V x‖ ≤ M)
    (n : ∀ x, 0 ≤ g x) (p : 0 ≤ η) (e : 0 ≤ E) (l' : 0 ≤ l)
    (r : ∀ x ∈ tsupport g, g x*l + ‖fderiv ℝ g x‖*M ≤ R)
    (a : MeasurableSet A) (u : A ⊆ tsupport g)
    (good : ∀ᵐ x ∂volume, x ∈ tsupport g → x ∉ A →
      (x ∈ D → g x*l ≤ fderiv ℝ g x (V x)) ∧ (x ∉ D → ‖V x‖ ≤ E*η)) :
    (∫ x in D, g x)*l ≤ (∫ x, fderiv ℝ g x (V x)) + (∫ x, ‖fderiv ℝ g x‖)*(E*η) +
      volume.real A * R := by
  have i := (detector_bound c k mv b).1
  have j := ((c.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    (μ:=volume) (k.fderiv ℝ).norm).mul_const (E*η)
  have fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono u) (IsCompact.measure_lt_top k)
  have v : Integrable (A.indicator (fun _ => R)) volume :=
    (integrable_indicator_iff a).mpr (integrableOn_const fin.ne)
  have h : Integrable (D.indicator (fun x => g x*l)) volume :=
    (integrable_indicator_iff d.measurableSet).mpr
      ((c.continuous.continuousOn.integrableOn_compact d).mul_const l)
  have q : D.indicator (fun x => g x*l) ≤ᵐ[volume] (fun x =>
      fderiv ℝ g x (V x) + ‖fderiv ℝ g x‖ * (E*η) + A.indicator (fun _ => R) x) := by
    filter_upwards [b,good] with x m g'
    by_cases y : x ∈ tsupport g
    · exact point_loss p e l' (n x) (m y) (r x y)
        (fun h => (g' y h).1) (fun h => (g' y h).2)
    rw [indicator_of_notMem (mt (@u x) y),fderiv_of_notMem_tsupport ℝ y]
    by_cases z : x ∈ D
    · simp [indicator_of_mem z,image_eq_zero_of_notMem_tsupport y]
    simp [indicator_of_notMem z]
  have ij : Integrable (fun x => fderiv ℝ g x (V x) + ‖fderiv ℝ g x‖ * (E*η)) volume :=
    i.add j
  have z := integral_mono_ae h (ij.add v) q
  simp only [Pi.add_apply] at z
  rw [integral_indicator d.measurableSet,integral_mul_const,integral_add ij v,
    integral_add i j,integral_mul_const,integral_indicator a,setIntegral_const,smul_eq_mul] at z
  exact z

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
