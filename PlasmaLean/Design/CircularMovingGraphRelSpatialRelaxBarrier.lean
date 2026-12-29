/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCollarTrials

/-! # Damping of a continuous observable from its integral balance -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

variable {F G D : ℝ → ℝ} {A B κ : ℝ}

/-- Only the measured values of F, including at the endpoints, are used.
The differential equation for F can be given almost everywhere. -/
structure Balance (F D : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 10)
  step : ∀ s ∈ Icc (0:ℝ) 10, ∀ t ∈ Icc (0:ℝ) 10, s ≤ t →
    F t - F s = ∫ v in Ioc s t, D v

theorem Balance.neg (h : Balance F D) : Balance (-F) (-D) := by
  refine ⟨h.cont.neg,?_⟩
  intro s hs t ht st
  simp only [Pi.neg_apply,integral_neg,← h.step s hs t ht st]
  ring

theorem Balance.barrier (h : Balance F D) (init : F 0 ≤ B)
    (push : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), B < F s → D s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) : F t ≤ B := by
  let S := Icc 0 t ∩ F ⁻¹' Iic B
  have c : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((h.cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u,hu,b⟩ := c.exists_isMaxOn ⟨0,⟨le_rfl,ht.1⟩,init⟩ continuousOn_id
  have k : F t - F u ≤ 0 := by
    rw [h.step u ⟨hu.1.1,hu.1.2.trans ht.2⟩ t ht hu.1.2]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hu.1.1 ht.2) push,
      ae_restrict_mem measurableSet_Ioc] with s p hs
    apply p
    exact lt_of_not_ge fun e => hs.1.not_ge
      (b (show s ∈ S from ⟨⟨hu.1.1.trans hs.1.le,hs.2⟩,e⟩))
  exact (sub_nonpos.mp k).trans hu.2

/-- If a signed moment is pulled towards another, its maximum is
controlled by that target plus the ratio of forcing to relaxation rate. -/
theorem Balance.damp (h : Balance F D) (init : |F 0| ≤ A+B)
    (pk : 0 ≤ κ) (target : ∀ t ∈ Icc (0:ℝ) 10, |G t| ≤ A)
    (res : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), |D s + κ * (F s - G s)| ≤ κ * B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) : |F t| ≤ A+B := by
  refine abs_le.mpr ⟨neg_le.mp (h.neg.barrier (neg_le.mp (abs_le.mp init).1) ?_ ht),
    h.barrier (abs_le.mp init).2 ?_ ht⟩
  · filter_upwards [res,ae_restrict_mem measurableSet_Ioc] with s e hs k
    have a := (abs_le.mp (target s (Ioc_subset_Icc_self hs))).1
    simp only [Pi.neg_apply] at k ⊢
    have m := mul_le_mul_of_nonneg_left (by linarith : F s - G s ≤ -B) pk
    linarith only [m,(abs_le.mp e).1]
  filter_upwards [res,ae_restrict_mem measurableSet_Ioc] with s e hs k
  have a := (abs_le.mp (target s (Ioc_subset_Icc_self hs))).2
  have m := mul_le_mul_of_nonneg_left (by linarith : B ≤ F s - G s) pk
  linarith only [m,(abs_le.mp e).2]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
