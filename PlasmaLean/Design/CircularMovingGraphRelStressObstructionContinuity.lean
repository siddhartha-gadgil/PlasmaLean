/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionBalance

/-! # Smooth pressure probes have continuous readings -/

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

/-- A compactly supported detector only sees the bound on the vessel. -/
theorem probe_bound (mw : MeasurableSet W) (s : tsupport g ⊆ W)
    (b : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂volume, ‖g x * f x‖ ≤ ‖g x‖ * M := by
  filter_upwards [(ae_restrict_iff' mw).mp b] with x h
  by_cases z : x ∈ W
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport (mt (@s x) z)]

/-- A continuous detector with support in the vessel pairs integrably
with each bounded measurable slice. -/
theorem probe_integrable (mw : MeasurableSet W) (c : Continuous g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) (m : Measurable f) (b : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) :
    Integrable (fun x => g x * f x) := by
  exact ((c.norm.integrable_of_hasCompactSupport k.norm).mul_const M).mono'
    (c.measurable.mul m).aestronglyMeasurable (probe_bound mw s b)

/-- The weak balance and the source bound give continuity at every time,
without any pointwise-in-space continuity of the matter representative. -/
theorem probe_continuous (mw : MeasurableSet W) (b : Balance W 10 M ρ S J)
    (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ W) :
    ContinuousOn (testMass g ρ) (Icc (0:ℝ) 10) := by
  obtain ⟨i,e⟩ := b.weak g c k s
  have m : StronglyMeasurable (testMass g S) :=
    StronglyMeasurable.integral_prod_right
      ((c.continuous.measurable.comp measurable_snd).mul b.measurable).stronglyMeasurable
  have a : IntegrableOn (testMass g S) (uIcc (0:ℝ) 10) := by
    rw [uIcc_of_le b.duration]
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top m.aestronglyMeasurable
      (∫ x, ‖g x‖ * M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_integral_le_of_norm_le
      ((c.continuous.norm.integrable_of_hasCompactSupport k.norm).mul_const M)
      (probe_bound mw s (b.source t ht))
  have t := intervalIntegral.continuousOn_primitive_interval a
  have u := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff').mp i)
  rw [uIcc_of_le b.duration] at t u
  apply ((t.add u).add (continuousOn_const (c:=testMass g ρ 0))).congr
  intro z hz
  exact sub_eq_iff_eq_add.mp (e 0 ⟨le_rfl,b.duration⟩ z hz)

/-- Smooth tests distinguish any two distinct density slices in the vessel. -/
theorem separates (op : IsOpen W) (b : Balance W 10 M ρ S J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) (n : ¬ (ρ t =ᵐ[volume.restrict W] ρ 0)) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      testMass g ρ t ≠ testMass g ρ 0 := by
  by_contra! h
  have q := b.density 0 ⟨le_rfl,b.duration⟩
  have p := b.density t ht
  have j (u) (hu : u ∈ Icc (0:ℝ) 10) : LocallyIntegrableOn (ρ u) W volume := by
    rw [locallyIntegrableOn_iff op.isLocallyClosed]
    intro D s k
    exact IntegrableOn.of_bound k.measure_lt_top (b.density u hu).1.aestronglyMeasurable M
      (ae_restrict_of_ae_restrict_of_subset s (b.density u hu).2)
  have e := (j t ht).sub (j 0 ⟨le_rfl,b.duration⟩)
  apply n
  have z : ∀ᵐ x ∂volume, x ∈ W → (ρ t - ρ 0) x = 0 := by
    apply op.ae_eq_zero_of_integral_contDiff_smul_eq_zero e
    intro g c k s
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    rw [integral_sub (probe_integrable op.measurableSet c.continuous k s p.1 p.2)
      (probe_integrable op.measurableSet c.continuous k s q.1 q.2)]
    exact sub_eq_zero.mpr (h g c k s)
  filter_upwards [(ae_restrict_iff' op.measurableSet).mpr z] with x hx
  exact sub_eq_zero.mp hx

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
