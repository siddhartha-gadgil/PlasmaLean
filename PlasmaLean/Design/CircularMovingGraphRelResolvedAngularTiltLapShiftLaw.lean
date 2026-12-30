/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftTrace

/-! # Shift identity for angular impulses on a stopped pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

open Triangle

include r in
theorem shift_law (a : Regular b) (c : ContDiff ℝ 1 K) (ht : t ∈ Icc 0 T) :
    ShiftLaw m b K f t := by
  let H := fun u => ∫ w : Ray, (∫ s in (0:ℝ)..(t-u), due m b K f t u w s) ∂sphereLaw
  obtain ⟨i,e⟩ := swap (due_joint r a c ht) ht.1
  have d : H =ᵐ[volume.restrict (Icc 0 t)] slope m b K f t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    unfold H slope
    apply integral_congr_ae
    filter_upwards with w
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (sub_nonneg.mpr hu.2)] at hs
    exact due_split r a c t u w ⟨hs.1,(hs.2.trans (sub_le_self _ hu.1)).trans ht.2⟩
  change IntervalIntegrable H volume 0 t at i
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1] at i
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (i.congr d),?_⟩
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,
    ← integral_congr_ae d,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  refine e.trans ?_
  unfold impulse
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  rw [← intervalIntegral.integral_neg,sub_zero]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simpa only [pull,sub_zero] using full_shift r a c ht w hs

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
