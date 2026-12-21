/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleCurrent
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating over the conductor disk and one angular period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set MeasureTheory Metric Real

theorem disk_fubini {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} {G : DiskPoint × ℝ → E} (hc : ContinuousOn G (closedBall 0 ρ ×ˢ Icc 0 (2*π))) :
    (∫ q in (closedBall 0 ρ ×ˢ Ico 0 (2*π)), G q) =
      ∫ p in closedBall (0 : DiskPoint) ρ, ∫ t in (0:ℝ)..2*π, G (p,t) := by
  have hf : IntegrableOn G (closedBall 0 ρ ×ˢ Ico 0 (2*π)) (volume.prod volume) :=
    (hc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ico_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod G hf]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro p _
  dsimp only
  rw [intervalIntegral.integral_of_le two_pi_pos.le,integral_Ico_eq_integral_Ioc]

end PlasmaLean.Circular.CoilControl
