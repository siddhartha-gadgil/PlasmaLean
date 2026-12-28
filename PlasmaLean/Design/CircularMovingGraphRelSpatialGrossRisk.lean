/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossExit

/-! # Inverse-length control of all possible starting positions -/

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


namespace Gross

/-- An upper bound on the fraction of each homogeneous cohort which
can exit at least once, regardless of turning or scattering. -/
structure Thin (A : Set Space) (frac : ℝ) : Prop where
  meas : MeasurableSet A
  small : volume.real (risk A) ≤ frac * volume.real A

theorem Thin.mono {A : Set Space} {a b : ℝ} (h : Thin A a) (e : a ≤ b) : Thin A b :=
  ⟨h.meas,h.small.trans (mul_le_mul_of_nonneg_right e measureReal_nonneg)⟩

theorem thin {A : Set Space} (reg : Regular A) (pos : 0 < volume.real A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ D : ℝ in atTop, Thin (region A D) (K / D) := by
  obtain ⟨M,pm,good⟩ := common_tube reg reg Cuts.empty (by simp) Subset.rfl
    (mul_pos light_pos (by norm_num : (0:ℝ) < 10))
  refine ⟨M / volume.real A,div_pos pm pos,?_⟩
  filter_upwards [good,eventually_ge_atTop (1:ℝ)] with D h k
  have pd : 0 < D := zero_lt_one.trans_le k
  obtain ⟨bad,t⟩ := h
  rw [region,Dilation.scaled_region pd]
  refine ⟨(reg.scale k).op.measurableSet,?_⟩
  have sub : risk (Dilation.back D ⁻¹' A) ⊆ bad := inter_subset_right.trans t.inner
  refine ((measureReal_mono sub t.finite).trans t.size).trans_eq ?_
  rw [Dilation.volume_scale pd reg.op.measurableSet]
  field_simp

theorem small_risk {A : Set Space} (reg : Regular A) (pos : 0 < volume.real A)
    {frac : ℝ} (pf : 0 < frac) : ∀ᶠ D : ℝ in atTop, Thin (region A D) frac := by
  obtain ⟨K,_,h⟩ := thin reg pos
  filter_upwards [h,((tendsto_const_nhds (x:=K)).div_atTop tendsto_id).eventually
    (gt_mem_nhds pf)] with D a b
  exact a.mono b.le

theorem Thin.apportion {A : Set Space} {frac : ℝ} (h : Thin A frac)
    (stock : Set Space → ℝ) {k : ℝ} (pk : 0 ≤ k)
    (uniform : ∀ U ⊆ A, MeasurableSet U → stock U = volume.real U * k) :
    stock (risk A) ≤ frac * stock A := by
  rw [uniform (risk A) inter_subset_left (risk_measurable h.meas),uniform _ Subset.rfl h.meas,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.small pk

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
