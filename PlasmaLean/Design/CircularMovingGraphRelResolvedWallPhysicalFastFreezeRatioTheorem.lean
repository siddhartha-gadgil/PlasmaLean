/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioRead

/-! # Paid solutions from physical geometry and two volume inequalities -/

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



variable {Q R : ℝ}

theorem Controlled.held_cut (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (a : FaceTest J M (w/Λ) R) (q : 0 ≤ Q) (g : GainCut v W Q)
    (m : HeatCut v W (heldIn (129/128))) :
    Achieves d L hi Q := by
  have k := f.held_invoice h fl bw mw v.v.dom.oo.measurableSet.compl (a.quiet d) (a.ceiling d)
  rw [regional_outside] at k
  exact f.joint_cut h cover fl bw mw a q g m k

theorem Achieves.funded (h : Achieves d L hi 16.398) :
    ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      (∀ i, i ≠ 5 → H ≤ α i) →
        (∃ r : Physical d L hi α K, Funded r) ∧
        ∀ {K'} (r : Physical d L hi α K'), Funded r := by
  obtain ⟨H,p,K,l,u⟩ := h
  refine ⟨H,p,K,l,?_⟩
  intro α n j
  obtain ⟨⟨r⟩,g⟩ := u α n j
  exact ⟨⟨r,(g r).1.funded (g r).2⟩,fun r => (g r).1.funded (g r).2⟩

/-- A single momentum cutoff is sufficient before choosing the length,
geometry of the correction region, or target gain. -/
theorem fixed_ratio (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y) (pw : 0 < w) :
    ∃ L₀ > b.Q+2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {Λ R : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
      Bornology.IsBounded W → MeasurableSet W → FaceTest J M (w/Λ) R →
      ∀ Q ≥ (0:ℝ), GainCut v W Q → HeatCut v W (heldIn (129/128)) → Achieves d L hi Q := by
  obtain ⟨L₁,g,c⟩ := fixed_chamber b pw
  obtain ⟨L₂,_,r⟩ := charged_controlled b pw
  refine ⟨max L₁ L₂,g.trans_le (le_max_left ..),?_⟩
  intro L l F f hi Λ R W S d bw mw a Q q j k
  exact (r L (max_le_iff.mp l).2 F f hi d).held_cut
    (c L (max_le_iff.mp l).1 F f hi d) cover f bw mw a q j k

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
