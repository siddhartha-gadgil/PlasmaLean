/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioBand

/-! # A sufficient length from a finite current test at the chosen radius -/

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
variable {r R δ Z B : ℝ} {b₀ : Family J x (Spatial.chargeUnit Gyro.epsVac) M 10}

/-- A sufficient joint length test. Z is measured in metres per
reference unit. The product Zr is the launch smoothing width. -/
theorem current_size (f : Fixed b₀ W S δ) (cover : Covers b₀ y)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (hr : r ∈ Ioc (0:ℝ) δ) (a : FaceTest J M r R)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128)))
    (k : 0 ≤ B) (h : CurrentPrice J cold r B)
    (z : 0 < Z) (size : 0.008941 * B ≤ Z*r) :
    PaidPulse b₀ W S (r*(Z/SI.light)) (Z/SI.light) := by
  have t := Spatial.light_pos
  have p := hr.1
  have e : r * (Z/SI.light) / (Z/SI.light) = r := mul_div_cancel_right₀ _ (div_pos z t).ne'
  have a₀ : FaceTest J M (r*(Z/SI.light)/(Z/SI.light)) R := by rwa [e]
  obtain ⟨d⟩ := f.at_price (radius_sharp x v.sharp)
    (Spatial.charge_pos (by norm_num [Gyro.epsVac])) (mul_pos p (div_pos z t)) (div_pos z t)
    (by rw [e]; exact hr.2) a₀.stress (by rw [e]; exact h)
    (si_enough (radius_sharp x v.sharp) k (by
      rw [mul_left_comm SI.light r,mul_div_cancel₀ _ t.ne',mul_comm r]
      linarith only [size,k]))
  exact ratio_pulse d cover bw mw a₀ g m

/-- This interval is qualitative. Testing a particular width requires
the actual sign, jump and correction data at that width. -/
theorem length_interval (f : Fixed b₀ W S δ) (cover : Covers b₀ y)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128)))
    (j : ∀ z ∈ frontier (inside v), ‖v.v.F z - v.v.G z‖ ^ 2 < 6.4)
    (k : ∀ z ∈ frontier (outsideRegion v),
      ‖v.v.G z - (v.H z + v.v.correction.Y z)‖ ^ 2 < 5.9)
    (p : 0 < B) (u₀ : ∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) :
    ∃ s ∈ Ioc (0:ℝ) δ, ∀ r ∈ Ioc (0:ℝ) s,
      metres J x Gyro.epsVac r (S r) ≤ min 0.0853 (0.0193*B) / r ∧
      ∀ Z > (0:ℝ), metres J x Gyro.epsVac r (S r) ≤ Z ↔
        PaidPulse b₀ W S (r*(Z/SI.light)) (Z/SI.light) := by
  obtain ⟨h,b,a⟩ := face_interval J M f.radius.1 j k
  obtain ⟨q,l,n,_⟩ := f.meters_sharp v.sharp p u₀
  obtain ⟨c,i,o,_⟩ := f.absolute_sharp v.sharp
  refine ⟨min h (min q c),⟨lt_min b.1 (lt_min l.1 i.1),(min_le_left ..).trans b.2⟩,?_⟩
  intro r w
  obtain ⟨e,f₀,t⟩ := (show r ≤ h ∧ r ≤ q ∧ r ≤ c by simpa only [le_min_iff] using w.2)
  obtain ⟨R,h₁⟩ := a r ⟨w.1,e⟩
  refine ⟨?_,fun Z z => ratio_size f cover bw mw ⟨w.1,e.trans b.2⟩ h₁ g m z⟩
  rw [metres,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_min (o r ⟨w.1,t⟩) (n r ⟨w.1,f₀⟩)) w.1.le

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
