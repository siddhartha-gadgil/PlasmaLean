/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsSector

/-! # A pathwise displacement bound and a conditional velocity error -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}

structure Follows (L : Cloud) (v : Space) (δ : ℝ) (a b : ℝ) (u : ℝ → Space) : Prop where
  local_velocity : ∀ᵐ t ∂volume.restrict (Icc a b),
    ‖deriv u t-v‖ ≤ δ ∧
      ∀ᵐ m ∂conditional L (t,u t), ‖transportVelocity m-deriv u t‖ ≤ 2*δ
  interval : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
    ‖(u t-u s) - (t-s) • v‖ ≤ δ * (t-s)

theorem bounded_intervals {a b : ℝ} {u : ℝ → Space} (d : Trajectory D a b u)
    (k : ∀ᵐ t ∂volume.restrict (Icc a b), ‖deriv u t-v‖ ≤ δ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (st : s ≤ t) :
    ‖(u t-u s) - (t-s) • v‖ ≤ δ * (t-s) := by
  have h : AbsolutelyContinuousOnInterval u s t :=
    (Current.lipschitz d).lipschitzOnWith.absolutelyContinuousOnInterval
  have i := h.intervalIntegrable_deriv_of_finiteDimensional
  have z : ∀ᵐ r ∂volume.restrict (Ioc s t), ‖deriv u r-v‖ ≤ δ :=
    ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) k
  rw [← h.integral_deriv_eq_sub_of_finiteDimensional,
    ← intervalIntegral.integral_const,← intervalIntegral.integral_sub i intervalIntegrable_const,
    intervalIntegral.integral_of_le st]
  have l := norm_integral_le_of_norm_le
    (integrableOn_const (C:=δ) measure_Ioc_lt_top.ne) z
  simpa only [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr st),
    smul_eq_mul,mul_comm δ] using l

theorem Around.follows (k : Around i w v δ) (y : SI.System W) (a : ContDiff ℝ ∞ w)
    {b e : ℝ} {u : ℝ → Space} (d : Trajectory D b e u)
    (r : ∀ᵐ t ∂volume.restrict (Icc b e), ObservationAt (cloud y i w) (t,u t) (deriv u t)) :
    Follows (cloud y i w) v δ b e u := by
  have l := r.mono fun t ht => k.expected y a ht
  refine ⟨?_,fun _ hs _ ht st => bounded_intervals d l hs ht st⟩
  filter_upwards [l] with t ht
  refine ⟨ht,?_⟩
  filter_upwards [k.sector y a (t,u t)] with m hm
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
    (add_le_add hm ((norm_sub_rev _ _).trans_le ht))

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
