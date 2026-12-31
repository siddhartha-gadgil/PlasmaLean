/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioData

/-! # The two reference inequalities as separate and joint pulse conclusions -/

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



variable {Q R I : ℝ}

/-- The gain test has no dependence on the self-heating reserve. -/
theorem Controlled.gain_cut (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (a : FaceTest J M (w/Λ) R) (q : 0 ≤ Q) (g : GainCut v W Q) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), Exceeds r Q := by
  have j := a.gain_margin d y bw mw q g
  let η := (17589 * referenceYield x y Λ (expand Λ W)ᶜ 10 -
    Q * (50 * inventorySize x J ε w Λ S)) / 175891
  have e : 0 < η := div_pos (sub_pos.mpr j) (by norm_num)
  obtain ⟨v₀⟩ := radials b cover h.room fl hi
  obtain ⟨H,k,u⟩ := f.rates h v₀ mw e
  refine ⟨H,k,?_⟩
  intro α n l K r
  refine (u α n l r).exceeds q ?_
  unfold η
  linarith only [j]

/-- A geometric self-heating test for any proved interior coefficient. -/
theorem Controlled.heat_cut (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (a : FaceTest J M (w/Λ) R) (u : HeatCut v W I)
    (cost : Invoice d L hi (Λ^3 * (I * insideVolume v W))) :
    ∃ H > (0 : ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), SelfHeating r := by
  have j := a.heat_margin d y bw mw u
  let η := (0.0111 * referenceStock v Λ (expand Λ W)ᶜ -
    (0.00004 * inventorySize x J ε w Λ S + Λ^3 * (I * insideVolume v W))) / 3504
  have e : 0 < η := div_pos (sub_pos.mpr j) (by norm_num)
  obtain ⟨v₀⟩ := radials b cover h.room fl hi
  obtain ⟨H,k,l⟩ := f.rates h v₀ mw e
  obtain ⟨L₀,_,j₀⟩ := cost η e
  refine ⟨max H L₀,k.trans_le (le_max_left ..),?_⟩
  intro α n t K r s hs
  have z := l α n (fun i a => (max_le_iff.mp (t i a)).1) r
  have w₀ := j₀ α n (fun i a => (max_le_iff.mp (t i a)).2) r
  exact z.bill_si mw (by unfold η; linarith only [j]) hs (w₀ s hs)

/-- Joint guarantee, with one rate and existence threshold. -/
def Achieves (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (Q : ℝ) : Prop :=
  ∃ H > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H ≤ α i) →
      Nonempty (Physical d L hi α K) ∧
      ∀ {K'} (r : Physical d L hi α K'), Exceeds r Q ∧ SelfHeating r

theorem Controlled.joint_cut (f : Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (fl : L ≤ F) (bw : Bornology.IsBounded W) (mw : MeasurableSet W)
    (a : FaceTest J M (w/Λ) R) (q : 0 ≤ Q) (g : GainCut v W Q) (u : HeatCut v W I)
    (cost : Invoice d L hi (Λ^3 * (I * insideVolume v W))) :
    Achieves d L hi Q := by
  obtain ⟨H,k,l⟩ := f.gain_cut h cover fl bw mw a q g
  obtain ⟨B,_,m⟩ := f.heat_cut h cover fl bw mw a u cost
  obtain ⟨T,_,K,v₀,t⟩ := h.laws
  refine ⟨max H (max B T),k.trans_le (le_max_left ..),K,v₀,?_⟩
  intro α n j
  obtain ⟨r,_⟩ := t α n (fun i a =>
    (max_le_iff.mp (max_le_iff.mp (j i (by rintro rfl; exact a rfl))).2).2)
  exact ⟨⟨r⟩,fun r => ⟨l α n (fun i w => (max_le_iff.mp (j i w)).1) r,
    m α n (fun i w => (max_le_iff.mp (max_le_iff.mp (j i w)).2).1) r⟩⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
