/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioNumbers
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTwenty
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthEndpoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthCharge

/-! # The paid pulse at the exact critical thickness and physical length -/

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



open Width
variable {r R δ Z : ℝ}

/-- At this launch the full reserve and gain hold from launch to the
ten-second slice, with existence for each admitted rate vector. -/
def PaidPulse (b : Family J x (Spatial.chargeUnit ε) M 10)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (w Λ : ℝ) : Prop :=
  ∃ d : Loaded b W S w Λ, ∃ L₀ > b.Q+2,
    ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      (∀ i, i ≠ 5 → H ≤ α i) →
        (∃ z : Physical d L hi α K, Funded z) ∧
        ∀ {K'} (z : Physical d L hi α K'), Funded z

theorem ratio_pulse (d : Loaded b W S w Λ) (cover : Covers b y)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (a : FaceTest J M (w/Λ) R)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128))) :
    PaidPulse b W S w Λ := by
  obtain ⟨L₀,l,h⟩ := fixed_ratio b cover d.width
  exact ⟨d,L₀,l,fun L x F y hi => (h L x F y hi d bw mw a 16.398
    (by norm_num) g m).funded⟩

/-- For accepted geometry and volume tests, the exact sign threshold at
each relative radius is also the exact threshold for the paid launch
in metres per reference unit. -/
theorem ratio_size (f : Fixed b W S δ) (cover : Covers b y)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (hr : r ∈ Ioc (0:ℝ) δ) (a : FaceTest J M r R)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128))) (z : 0 < Z) :
    metres J x ε r (S r) ≤ Z ↔ PaidPulse b W S (r*(Z/SI.light)) (Z/SI.light) := by
  have t := Spatial.light_pos
  have p := hr.1
  have k := f.iff hr (mul_pos p (div_pos z t))
  rw [mul_div_cancel_left₀ _ p.ne'] at k
  have e : r * (Z/SI.light) / (Z/SI.light) = r := mul_div_cancel_right₀ _ (div_pos z t).ne'
  rw [metres,← le_div_iff₀' t,div_le_iff₀ p,mul_comm (Z/SI.light),← k]
  constructor
  · rintro ⟨d⟩
    exact ratio_pulse d cover bw mw (by rw [e]; exact a) g m
  rintro ⟨d,_⟩
  exact ⟨d⟩

/-- Two-millimetre criterion with explicit jump and tube-volume
requirements. The face separation is already present in Cap.TwoMM. -/
theorem two_mm {b : Family J x (Spatial.chargeUnit Gyro.epsVac) M 10}
    (k : Width.Cap.TwoMM u) (f : Fixed b W S δ) (cover : Covers b y)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (h : 0.0001 ≤ δ) (p : M ≤ 78.125)
    (j : JumpBudget (inside v) J.F 0.0001 6.4)
    (l : JumpBudget (outsideRegion v) J.G 0.0001 5.9)
    (t : Rolling (outsideRegion v) R) (o : 0.02 ≤ R)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128))) :
    PaidPulse b W S (0.002/SI.light) (20/SI.light) := by
  obtain ⟨d⟩ := k.loaded v.sharp f h p
  have a : FaceTest J M ((0.002/SI.light)/(20/SI.light)) R := by
    rw [twenty_ratio]
    exact ⟨by linarith only [p],by simpa only [Separate,Apart,two_mul] using k.sep,
      j,l,t,by linarith only [o]⟩
  exact ratio_pulse d cover bw mw a g m

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
