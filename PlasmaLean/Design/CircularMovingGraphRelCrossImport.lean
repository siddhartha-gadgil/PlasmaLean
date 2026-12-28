/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossTraffic

/-! # Total absorbed auxiliary energy on any bounded part of the core -/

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


namespace Grey


open Bath


theorem cost_per_volume {F : Space → ℝ} {χ M t : ℝ} (c : Rel.Control)
    (p : 0 < χ) (cf : Continuous F) (lo : ∀ z, 4 ≤ F z) (hi : ∀ z, F z ≤ M)
    {D : Set Space} (bd : Bornology.IsBounded D) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z in D, (medium c p cf).energyBoost (source c χ 0) t z) ∈
      Icc 0 (volume.real D * (64*M*χ)) := by
  have a (z : Space) := boost_cost c p cf lo hi ht z
  refine ⟨integral_nonneg (fun z => (a z).1), (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs,mul_comm (volume.real D)]
  exact norm_setIntegral_le_of_norm_le_const bd.measure_lt_top (fun z _ => by
    rw [Real.norm_of_nonneg (a z).1]; exact (a z).2)

theorem ControlVolume.gross_small {D : Set Space} {ρ A χ e : ℝ}
    (w : ControlVolume ρ D A) (pρ : 0 < ρ) (pχ : 0 < χ) (he : 0 < e) :
    ∀ᶠ Λ : ℝ in atTop, 1 ≤ SI.light*Λ ∧
      ∀ t ∈ Icc (0:ℝ) 10, 2*A*(32*χ+52*χ^2)*t/(volume.real D*Λ) < e := by
  have p := Aperture.volume_positive w.regular (w.reference pρ)
  filter_upwards [eventually_gt_atTop (2*A*(32*χ+52*χ^2)*10/(e*volume.real D)),
    eventually_ge_atTop (1/SI.light),eventually_gt_atTop 0] with Λ h v pl
  refine ⟨(div_le_iff₀ light_pos).mp v |>.trans_eq (mul_comm _ _),?_⟩
  intro t ht
  have pa := w.positive
  refine (div_lt_iff₀ (mul_pos p pl)).mpr ?_
  have k := (div_lt_iff₀ (mul_pos he p)).mp h
  exact (mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*A*(32*χ+52*χ^2) by positivity)).trans_lt
    (k.trans_eq (by ring))

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
