/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockCut

/-! # Removing the spatial cutoff in weak tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


def masked (D : Set Space) (ρ : ℝ → Space → ℝ) (t : ℝ) := D.indicator (ρ t)

theorem mask_test (d : Regular D) (g : Space → ℝ) (ρ : ℝ → Space → ℝ) (t : ℝ) :
    testMass g (masked D ρ) t = ∫ x in D, g x * ρ t x := by
  have eq : (fun x => g x * masked D ρ t x) = D.indicator (fun x => g x * ρ t x) := by
    ext x
    by_cases h : x ∈ D
    · simp [masked,h]
    simp [masked,h]
  rw [testMass,eq,integral_indicator d.op.measurableSet]

variable {χ : ℕ → Space → ℝ}

theorem Cutoff.limit (e : Cutoff D A χ) (d : Regular D)
    (m : Measurable (ρ t)) (b : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) (c : Continuous g) :
    Tendsto (fun n => testMass (fun x => χ n x * g x) ρ t) atTop
      (𝓝 (testMass g (masked D ρ) t)) := by
  have i := integrable_mul d c m b
  have z : Tendsto (fun n => ∫ x in D, χ n x * g x * ρ t x) atTop
      (𝓝 (∫ x in D, g x * ρ t x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x * ρ t x‖) _ i.norm
    · intro n
      filter_upwards with x
      rw [mul_assoc,norm_mul,Real.norm_of_nonneg (e.unit _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (e.unit _ _).2
    · filter_upwards [ae_restrict_mem d.op.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [e.full x hx] with n hn
      rw [hn,one_mul]
    intro n
    exact (((e.smooth n).continuous.measurable.mul c.measurable).mul m).aestronglyMeasurable
  rw [mask_test d]
  exact z.congr' (.of_forall fun n => (restrict_test
    (tsupport_mul_subset_left.trans (e.support n)) ρ t).symm)

theorem Cutoff.source (e : Cutoff D A χ) (d : Regular D) (sub : D ⊆ W)
    (h : Balance W 10 M ρ S J) (c : Continuous g) (ha : a ∈ I) (hb : b ∈ I) :
    Tendsto (fun n => ∫ t in a..b, testMass (fun x => χ n x * g x) S t) atTop
      (𝓝 (∫ t in a..b, testMass g (masked D S) t)) := by
  obtain ⟨B,k⟩ := d.bd.isCompact_closure.exists_bound_of_continuousOn c.continuousOn
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => volume.real D * (B*M)) _ _ intervalIntegrable_const
  · filter_upwards with t ht
    exact e.limit (ρ:=S) d (h.measurable.comp (measurable_const.prodMk measurable_id))
      (ae_restrict_of_ae_restrict_of_subset sub (h.source _ (uIcc_subset_Icc ha hb
        (uIoc_subset_uIcc ht)))) c
  · filter_upwards with n
    have m : StronglyMeasurable (testMass (fun x => χ n x * g x) S) :=
      StronglyMeasurable.integral_prod_right
        (((e.smooth n).continuous.measurable.mul c.measurable).comp measurable_snd |>.mul
          h.measurable).stronglyMeasurable
    exact m.aestronglyMeasurable
  filter_upwards with n
  filter_upwards with t ht
  rw [restrict_test (tsupport_mul_subset_left.trans (e.support n)),
    ← smul_eq_mul,← setIntegral_const]
  apply norm_integral_le_of_norm_le (integrableOn_const (C:=B*M) (d.bd.measure_lt_top (μ:=volume)).ne)
  filter_upwards [ae_restrict_mem d.op.measurableSet,ae_restrict_of_ae_restrict_of_subset sub
    (h.source _ (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)))] with x hx q
  rw [mul_assoc,norm_mul,Real.norm_of_nonneg (e.unit _ _).1]
  have v := k x (subset_closure hx)
  refine (mul_le_of_le_one_left (norm_nonneg _) (e.unit _ _).2).trans ?_
  rw [norm_mul]
  exact mul_le_mul v q (norm_nonneg _) ((norm_nonneg _).trans v)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
