/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueUniform

/-! # Time-local errors, including subintervals touching launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}
variable {r : Physical d L hi α K} {s : ℝ}

theorem interval_error {f g : ℝ → ℝ} (hs : s ∈ Icc 0 t)
    (a : IntervalIntegrable f volume 0 t) (b : IntervalIntegrable g volume 0 t)
    (k : ∀ u ∈ Icc 0 t, |f u - g u| ≤ η) :
    |((∫ u in (0:ℝ)..t, f u) - ∫ u in (0:ℝ)..s, f u) -
      ((∫ u in (0:ℝ)..t, g u) - ∫ u in (0:ℝ)..s, g u)| ≤ η * (t-s) := by
  have sub : uIcc (0:ℝ) s ⊆ uIcc (0:ℝ) t := by
    rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  have c : IntervalIntegrable f volume 0 s := a.mono_set sub
  have d : IntervalIntegrable g volume 0 s := b.mono_set sub
  have o := c.symm.trans a
  have p := d.symm.trans b
  rw [← intervalIntegral.integral_add_adjacent_intervals c o,
    ← intervalIntegral.integral_add_adjacent_intervals d p,
    add_sub_cancel_left,add_sub_cancel_left,← intervalIntegral.integral_sub o p,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=η) ?_).trans_eq ?_
  · intro u hu
    rw [uIoc_of_le hs.2] at hu
    exact k u ⟨hs.1.trans hu.1.le,hu.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]

theorem Readings.burn_between (o : Readings r y η) (p : U ⊆ (expand Λ W)ᶜ)
    (ht : t ∈ Icc 0 10) (hs : s ∈ Icc 0 t) :
    |(Stability.burn v.a.p b.P r.cells U t - Stability.burn v.a.p b.P r.cells U s) -
      (referenceYield x y Λ U t - referenceYield x y Λ U s)| ≤ η * (t-s) := by
  obtain ⟨i,j⟩ := reference_integrable x y Λ U ht
  rw [← j,← (reference_integrable x y Λ U (Icc_subset_Icc_right ht.2 hs)).2]
  exact interval_error hs (meter_interval r (Operation.events_meter v.a.p b.box) ht U)
    i (fun _ h => o.count p (Icc_subset_Icc_right ht.2 h))

theorem Readings.burn (o : Readings r y η) (p : U ⊆ (expand Λ W)ᶜ)
    (ht : t ∈ Icc 0 10) :
    |Stability.burn v.a.p b.P r.cells U t - referenceYield x y Λ U t| ≤ η * t := by
  have e := o.burn_between p ht ⟨le_rfl,ht.1⟩
  rw [← (reference_integrable x y Λ U (by norm_num : (0:ℝ) ∈ Icc 0 10)).2] at e
  simpa only [Stability.burn,intervalIntegral.integral_same,sub_zero] using e

theorem Readings.deposited_between (o : Readings r y η) (p : U ⊆ (expand Λ W)ᶜ)
    (ht : t ∈ Icc 0 10) (hs : s ∈ Icc 0 t) :
    |(alphaEnergy v.a.p r.cells U t - alphaEnergy v.a.p r.cells U s) -
      (referenceHeat x y Λ U t - referenceHeat x y Λ U s)| ≤ η * (t-s) := by
  obtain ⟨i,j⟩ := alpha_reference x y Λ U ht
  rw [← j,← (alpha_reference x y Λ U (Icc_subset_Icc_right ht.2 hs)).2]
  exact interval_error hs (meter_interval r (Operation.deposit_meter v.a.p b.box) ht U)
    i (fun _ h => o.heat p (Icc_subset_Icc_right ht.2 h))

theorem Readings.deposited (o : Readings r y η) (p : U ⊆ (expand Λ W)ᶜ)
    (ht : t ∈ Icc 0 10) :
    |alphaEnergy v.a.p r.cells U t - referenceHeat x y Λ U t| ≤ η * t := by
  have e := o.deposited_between p ht ⟨le_rfl,ht.1⟩
  rw [← (alpha_reference x y Λ U (by norm_num : (0:ℝ) ∈ Icc 0 10)).2] at e
  simpa only [alphaEnergy,intervalIntegral.integral_same,sub_zero] using e

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
