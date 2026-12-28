/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionTest

/-! # Exponential moment obstruction to fixed stress with a vacuum exterior -/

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

variable {D W : Set Space} {M a b δ : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ} {X : Space}

/-- A bounded balance law rules out a uniformly positive directional
flux on a fixed compact region and zero flux on its exterior, even with
arbitrary bounded signed sources and nonstationary stored densities. -/
theorem no_floor (op : IsOpen W) (d : IsCompact D) (p : 0 < volume D)
    (s : D ⊆ W) (h : Balance W 10 M ρ S J)
    (ha : a ∈ Icc (0:ℝ) 10) (hb : b ∈ Icc (0:ℝ) 10) (ab : a < b)
    (pd : 0 < δ)
    (m : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᵐ x ∂volume.restrict W,
      (x ∈ D → δ ≤ ⟪X,J t x⟫) ∧ (x ∉ D → J t x = 0)) : False := by
  have l := sub_pos.mpr ab
  have pm := h.pos
  let k := (2*(2+(b-a))*M+1) / ((b-a)*δ)
  have pk : 0 < k := by unfold k; positivity
  have ec : k * ((b-a)*δ) = 2*(2+(b-a))*M+1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g,c,kg,sg,pg,mp,mg,e⟩ := probe d p op s X k
  have u := upper op h ha hb ab c kg sg pg
  have ti : IntervalIntegrable (testFlux g J) volume a b := by
    apply (h.weak g c kg sg).1.mono_set
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact uIcc_subset_Icc ha hb
  have lower : (∫ _ in a..b, (∫ x in D, g x) * (k*δ)) ≤ ∫ t in a..b, testFlux g J t := by
    apply intervalIntegral.integral_mono_ae_restrict ab.le intervalIntegrable_const ti
    filter_upwards [m,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact lower_point op d s h ⟨ha.1.trans ht'.1,ht'.2.trans hb.2⟩ ht c sg pg pk.le e
  rw [intervalIntegral.integral_const,smul_eq_mul] at lower
  have j := (lower.trans u).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right mg pm) (show 0 ≤ 2+(b-a) by positivity))
  linarith only [j,congrArg (fun z => z * ∫ x in D, g x) ec,mp]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
