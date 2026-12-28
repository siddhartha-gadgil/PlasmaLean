/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetMeter
public import PlasmaLean.Design.CircularMovingGraphRelOnsetPerformance

/-! # One power cap covers all radii, settings and realizations -/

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


namespace Booster

open Grey PhotonCost

variable {S : Set Space} {m : Medium} {q C : ℝ}

/-- The bound is fixed without reference to a history. C is a
per-electron power limit in keV/s uniformly across the region S. -/
def peak (S : Set Space) (C : ℝ) : ℝ≥0 :=
  (10^20*Fusion.keV*C*volume.real S).toNNReal

theorem budget (bd : Bornology.IsBounded S) {t : ℝ} (p : 0 ≤ C)
    (a : ∀ z, m.boost q t z ∈ Icc 0 C) (D : Set Space) :
    watts m q S D t ∈ Icc (0:ℝ) (peak S C) := by
  have k := mul_pos (by norm_num : (0:ℝ) < 10^20) kev_pos
  have j := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (f:=m.boost q t) (s:=D ∩ S) (bd.subset inter_subset_right).measure_lt_top
    (C:=C) (fun z _ => by rw [Real.norm_of_nonneg (a z).1]; exact (a z).2)
  refine ⟨mul_nonneg k.le (integral_nonneg fun z => (a z).1),?_⟩
  unfold watts peak
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  rw [mul_assoc _ C]
  refine mul_le_mul_of_nonneg_left ?_ k.le
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (j.trans
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right bd.measure_lt_top.ne) p)))

theorem increasing (bd : Bornology.IsBounded S) {t : ℝ}
    (a : ∀ z, 0 ≤ m.boost q t z) {D E : Set Space} (sub : D ⊆ E) :
    watts m q S D t ≤ watts m q S E t := by
  have c : Continuous (m.boost q t) :=
    (m.continuous_boost q).comp (continuous_const.prodMk continuous_id)
  have k : IntegrableOn (m.boost q t) (E ∩ S) :=
    (c.continuousOn.integrableOn_compact bd.isCompact_closure).mono_set
      (inter_subset_right.trans subset_closure)
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set k (.of_forall a)
    (by exact Eventually.of_forall (fun _ h => ⟨sub h.1,h.2⟩)))
    (mul_nonneg (by norm_num) kev_pos.le)

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
