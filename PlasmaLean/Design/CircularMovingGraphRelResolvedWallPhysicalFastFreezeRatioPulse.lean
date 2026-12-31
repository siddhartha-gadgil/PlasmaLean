/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioLength

/-! # A funded physical pulse for every sufficiently narrow correction region -/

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

/-- The correction can be chosen after testing its support region.
Once chosen, it applies on a single positive interval of relative widths.
This does not assert a numerical lower bound on the interval endpoint. -/
theorem ratio_launch (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (o : IsOpen W) (a : faces v ⊆ W) (bw : Bornology.IsBounded W)
    (g : GainCut v W 16.398) (m : HeatCut v W (heldIn (129/128)))
    (j : ∀ z ∈ frontier (inside v), ‖v.v.F z - v.v.G z‖ ^ 2 < 6.4)
    (k : ∀ z ∈ frontier (outsideRegion v),
      ‖v.v.G z - (v.H z + v.v.correction.Y z)‖ ^ 2 < 5.9)
    {B : ℝ} (p : 0 < B) (u₀ : ∀ᵐ z ∂sheets v, ‖u.weight z‖ ≤ B) :
    ∃ M > (0:ℝ), ∃ S : ℝ → Ray.MatrixField,
      ∃ b : Family J x (Spatial.chargeUnit Gyro.epsVac) M 10, ∃ δ > (0:ℝ),
      Fitted J W M S ∧ Covers b y ∧ Fixed b W S δ ∧
      ∀ r ∈ Ioc (0:ℝ) δ, ∀ Z ≥ min 0.0853 (0.0193*B) / r,
        PaidPulse b W S (r*(Z/SI.light)) (Z/SI.light) := by
  obtain ⟨M,S,δ,h⟩ := Width.geometry J o a
  obtain ⟨b,c,s,f⟩ := h.family x y (Spatial.charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac]))
  obtain ⟨t,l,i⟩ := length_interval f c bw o.measurableSet g m j k p u₀
  refine ⟨M,h.positive,S,b,t,l.1,h.fitted,c,?_,?_⟩
  · exact ⟨⟨l.1,l.2.trans f.radius.2⟩,fun r v => f.price r (Ioc_subset_Ioc_right l.2 v),
      fun u v z => f.sign u v (z.trans l.2),fun u v z => f.load u v (z.trans l.2)⟩
  intro r e Z w
  obtain ⟨b₀,a₀⟩ := i r e
  have h₁ : 0 < min (0.0853:ℝ) (0.0193*B) := lt_min (by norm_num) (by positivity)
  exact (a₀ Z ((div_pos h₁ e.1).trans_le w)).mp (b₀.trans w)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
