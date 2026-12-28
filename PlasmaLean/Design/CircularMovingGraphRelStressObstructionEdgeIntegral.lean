/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeLoss

/-! # An integrated bound on the total virial deficit -/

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

variable {D A W : Set Space} {M R E η l : ℝ} {g : Space → ℝ}
  {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

/-- Account separately for the prescribed pointwise error on good
points and the total volume of bad points. -/
theorem flux_loss (d : IsCompact D) (mw : MeasurableSet W)
    (b : Balance W 10 M ρ S J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W)
    (n : ∀ x, 0 ≤ g x) (p : 0 ≤ η) (e : 0 ≤ E) (l' : 0 ≤ l)
    (r : ∀ x ∈ tsupport g, g x*l + ‖fderiv ℝ g x‖*M ≤ R)
    (a : MeasurableSet A) (u : A ⊆ tsupport g)
    (good : ∀ᵐ x ∂volume, x ∈ tsupport g → x ∉ A →
      (x ∈ D → g x*l ≤ fderiv ℝ g x (J t x)) ∧ (x ∉ D → ‖J t x‖ ≤ E*η)) :
    (∫ x in D, g x)*l ≤ testFlux g J t + (∫ x, ‖fderiv ℝ g x‖)*(E*η) +
      volume.real A * R := by
  have i := (slice_flux mw b c k s ht).1
  have j := ((c.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport
    (μ:=volume) (k.fderiv ℝ).norm).mul_const (E*η)
  have fin : volume A < ⊤ := lt_of_le_of_lt (measure_mono u) (IsCompact.measure_lt_top k)
  have v : Integrable (A.indicator (fun _ => R)) volume :=
    (integrable_indicator_iff a).mpr (integrableOn_const fin.ne)
  have h : Integrable (D.indicator (fun x => g x*l)) volume :=
    (integrable_indicator_iff d.measurableSet).mpr
      ((c.continuous.continuousOn.integrableOn_compact d).mul_const l)
  have q : D.indicator (fun x => g x*l) ≤ᵐ[volume] (fun x =>
      fderiv ℝ g x (J t x) + ‖fderiv ℝ g x‖ * (E*η) + A.indicator (fun _ => R) x) := by
    filter_upwards [(ae_restrict_iff' mw).mp (b.flux t ht),good] with x m g'
    by_cases y : x ∈ tsupport g
    · exact point_loss p e l' (n x) (m (s y)) (r x y)
        (fun h => (g' y h).1) (fun h => (g' y h).2)
    rw [indicator_of_notMem (mt (@u x) y),fderiv_of_notMem_tsupport ℝ y]
    by_cases z : x ∈ D
    · simp [indicator_of_mem z,image_eq_zero_of_notMem_tsupport y]
    simp [indicator_of_notMem z]
  have ij : Integrable (fun x => fderiv ℝ g x (J t x) + ‖fderiv ℝ g x‖ * (E*η)) volume :=
    i.add j
  have z := integral_mono_ae h (ij.add v) q
  simp only [Pi.add_apply] at z
  rw [integral_indicator d.measurableSet,integral_mul_const,integral_add ij v,
    integral_add i j,integral_mul_const,integral_indicator a,setIntegral_const,smul_eq_mul] at z
  exact z

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
