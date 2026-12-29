/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxNearby
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxBallistic

/-! # Translation detects the density jump and cancels the ambient material -/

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
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

variable {b d : ℝ} {U : Set Space}

def Step (D U : Set Space) (ρ : ℝ → Space → ℝ) (b d : ℝ) :=
  ∀ᵐ x ∂volume.restrict U, ρ 0 x = b + D.indicator (fun _ => d) x

namespace Step

theorem test (e : Step D U ρ b d) (j : MeasurableSet D) (u : MeasurableSet U)
    (sub : tsupport g ⊆ U) (i : Integrable g volume) :
    testMass g ρ 0 = (∫ x, g x) * b + (∫ x in D, g x) * d := by
  have a := (i.mul_const d).indicator j
  rw [← integral_mul_const,← integral_mul_const,← integral_indicator j,
    ← integral_add (i.mul_const b) a]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' u).mp e] with x h
  by_cases z : x ∈ U
  · rw [h z,mul_add]
    by_cases k : x ∈ D
    · rw [indicator_of_mem k,indicator_of_mem k]
    rw [indicator_of_notMem k,indicator_of_notMem k,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport (mt (@sub x) z),zero_mul,zero_mul,zero_add]
  by_cases k : x ∈ D
  · rw [indicator_of_mem k,image_eq_zero_of_notMem_tsupport (mt (@sub x) z),zero_mul]
  rw [indicator_of_notMem k]

theorem rate (e : Step D U ρ b d) (j : MeasurableSet D) (u : MeasurableSet U)
    (f : Frame W T H g v) (s : f.B ⊆ U) :
    translationRate g T v ρ = d * Surface.ballistic D g T v := by
  have y : tsupport g ⊆ f.B := by simpa only [shift_end] using f.inside T ⟨f.ready.1,le_rfl⟩
  have z := f.inside 0 ⟨le_rfl,f.ready.1⟩
  have k : HasCompactSupport (shift g T v 0) :=
    f.compact.of_isClosed_subset (isClosed_tsupport _) z
  rw [translationRate,e.test j u (y.trans s)
      (f.smooth.continuous.integrable_of_hasCompactSupport f.bounded),
    e.test j u (z.trans s) ((shift_smooth f.smooth).continuous.integrable_of_hasCompactSupport k),
    Surface.ballistic]
  simp only [shift,sub_zero]
  rw [integral_add_right_eq_self g]
  ring

end Step

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
