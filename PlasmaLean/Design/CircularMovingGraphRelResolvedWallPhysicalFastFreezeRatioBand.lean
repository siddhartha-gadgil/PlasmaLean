/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioSize
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdMeters

/-! # Admissible width intervals from reference geometry -/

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
variable {s r δ R : ℝ}

theorem nominal_fraction (v : Device τ β)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (p : volume.real W < 0.003147 * Stability.pulseVolume v.v) :
    GainCut v W 16.398 ∧ HeatCut v W (heldIn (129/128)) := by
  apply nominal_cuts v bw.measure_lt_top.ne
  have g : 0 ≤ volume.real W := measureReal_nonneg
  linarith only [stock_floor' v bw mw,p,g]

theorem ratio_band (v : Device τ β) :
    ∃ ρ B, 0 < ρ ∧ 0 < B ∧ ∀ s ∈ Ioc (0:ℝ) ρ,
      B*s < 0.003147 * Stability.pulseVolume v.v →
      GainCut v (thickening s (faces v)) 16.398 ∧
        HeatCut v (thickening s (faces v)) (heldIn (129/128)) := by
  obtain ⟨ρ,B,p,k,m⟩ := band_volume v
  refine ⟨ρ,B,p,k,?_⟩
  intro s e t
  exact nominal_fraction v (LaunchStress.faces_compact v).isBounded.thickening
    isOpen_thickening.measurableSet ((m e).trans_lt t)

theorem face_eventually (J : Gaps u) (M : ℝ)
    (j : ∀ z ∈ frontier (inside v), ‖v.v.F z - v.v.G z‖ ^ 2 < 6.4)
    (k : ∀ z ∈ frontier (outsideRegion v),
      ‖v.v.G z - (v.H z + v.v.correction.Y z)‖ ^ 2 < 5.9) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ R, FaceTest J M r R := by
  obtain ⟨R,g⟩ := u.last.rolling
  have hin : ∀ᶠ r in 𝓝[>] (0 : ℝ), JumpBudget (inside v) J.F r 6.4 :=
    jump_budget J.first v.v.dom.ci (fun z hz => by rw [J.first_trace hz]; exact j z hz)
  have hout : ∀ᶠ r in 𝓝[>] (0 : ℝ), JumpBudget (outsideRegion v) J.G r 5.9 :=
    jump_budget J.last v.v.dom.co (fun z hz => by rw [J.last_trace hz]; exact k z hz)
  have m : Tendsto (fun r => M * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (continuous_const.mul continuous_id).continuousAt : Tendsto (fun r => M*r) _ (𝓝 (M*0)))
  filter_upwards [hin,hout,apart_eventually v,
    Ioo_mem_nhdsGT (div_pos g.positive (by norm_num : (0:ℝ) < 200)),
    m.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with r i o a l f
  exact ⟨R,f.le,a,i,o,g,by linarith only [l.2]⟩

theorem face_interval (J : Gaps u) (M : ℝ) (p : 0 < δ)
    (j : ∀ z ∈ frontier (inside v), ‖v.v.F z - v.v.G z‖ ^ 2 < 6.4)
    (k : ∀ z ∈ frontier (outsideRegion v),
      ‖v.v.G z - (v.H z + v.v.correction.Y z)‖ ^ 2 < 5.9) :
    ∃ s ∈ Ioc (0:ℝ) δ, ∀ r ∈ Ioc (0:ℝ) s, ∃ R, FaceTest J M r R := by
  obtain ⟨a,l,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (face_eventually J M j k)
  change 0 < a at l
  refine ⟨min δ (a/2),⟨lt_min p (by linarith only [l]),min_le_left ..⟩,?_⟩
  intro r m
  exact h ⟨m.1,(m.2.trans (min_le_right ..)).trans_lt (by linarith only [l])⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
