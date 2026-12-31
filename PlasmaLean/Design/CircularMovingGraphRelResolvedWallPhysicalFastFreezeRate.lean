/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeMeters

/-! # Measured quiet-set estimates from launch through the whole pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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



def ColdMeter (r : Physical d L hi α K) (D : Set Space) (t η B : ℝ) :=
  let u := min t η * B * Real.sqrt (volume.real D)
  LocalMeters r D t u ∧
  |Stability.burn v.a.p b.P r.cells D t| ≤ u*t ∧
  |alphaEnergy v.a.p r.cells D t| ≤ u*t

theorem prefix_meter {g : ℝ → ℝ} {B : ℝ} (p : t ∈ Icc (0:ℝ) 10)
    (i : IntervalIntegrable g volume 0 t) (a : 0 ≤ B)
    (k : ∀ s ∈ Icc (0:ℝ) 10, |g s| ≤ min s η * B) :
    |∫ s in (0:ℝ)..t, g s| ≤ min t η * B * t := by
  refine (intervalIntegral.abs_integral_le_integral_abs p.1).trans ?_
  nth_rw 1 [show min t η*B*t = ∫ _ in (0:ℝ)..t, min t η*B by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] ]
  refine intervalIntegral.integral_mono_on p.1 i.abs intervalIntegrable_const ?_
  intro s j
  exact (k s ⟨j.1,j.2.trans p.2⟩).trans
    (mul_le_mul_of_nonneg_right (min_le_min j.2 le_rfl) a)

/-- A simultaneous bound for all quiet regions and all their finite
windows. At startup both cumulative errors are quadratic in time,
with linear times tolerance thereafter. -/
theorem Controlled.quiet_rate (c : Controlled d L hi) (h : Chamber d L hi) (f : L ≤ F) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ A : Set Space, MeasurableSet A → Quiet d A →
      ∀ D : Set Space, MeasurableSet D → volume D ≠ ⊤ → D ⊆ expand Λ A →
      ∀ t ∈ Icc (0:ℝ) 10, ColdMeter r D t η B := by
  obtain ⟨Y,y⟩ := h.limit
  obtain ⟨H,x,C,a,Z,b₀,g⟩ := c.power_forecast h f y
  let B := max C Z
  have j : 0 < B := a.trans_le (le_max_left ..)
  refine ⟨H,x,B,j,?_⟩
  intro η k α u l K r A m q D v n e t i
  have z {s : ℝ} := q.meters (D:=D) (t:=s) m h f y (g η k α u l r) k.1.le a.le b₀.le
  have w : 0 ≤ B * Real.sqrt (volume.real D) := by positivity
  refine ⟨z i v n e,?_,?_⟩
  · rw [mul_assoc (min t η),Stability.burn]
    refine prefix_meter i (meter_interval r (Operation.events_meter _ b.box) i D) w ?_
    intro s p
    rw [← mul_assoc]
    exact (z p v n e).1
  rw [mul_assoc (min t η),alphaEnergy]
  refine prefix_meter i (meter_interval r (Operation.deposit_meter _ b.box) i D) w ?_
  intro s p
  rw [← mul_assoc]
  exact (z p v n e).2.2.2

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
