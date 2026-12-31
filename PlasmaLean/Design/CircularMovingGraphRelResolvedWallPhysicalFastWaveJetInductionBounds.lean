/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionWork

/-! # Sharp magnetic cross-term range, equality cases and strict monotonicity -/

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
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

variable (d : Loaded b W S w Λ) {A B : Fin 6 → ℝ≥0∞}

theorem crossLoss_strict (a : A 0 ≤ B 0) (b : A 2 ≤ B 2) (k : A 0 < B 0 ∨ A 2 < B 2) :
    crossLoss d A < crossLoss d B := by
  have i (G) : IntegrableOn (delayed d G) (Ioc (0:ℝ) 1) :=
    (delayed_cont _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [crossLoss_formula,crossLoss_formula,← sub_pos,← integral_sub (i B) (i A)]
  have n : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] delayed d B - delayed d A := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
      (show ∀ᵐ s ∂volume, s ≠ (1:ℝ) by rw [ae_iff]; simp)] with s j p
    exact sub_nonneg.mpr (delayed_strict d a b k ⟨j.1,lt_of_le_of_ne j.2 p⟩).le
  apply (integral_pos_iff_support_of_nonneg_ae n ((i B).sub (i A))).mpr
  have h : Ioo (0:ℝ) 1 ⊆ Function.support (delayed d B - delayed d A) :=
    fun _ j => (sub_pos.mpr (delayed_strict d a b k j)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self]
  norm_num

theorem crossLoss_pos (k : 0 < A 0 ∨ 0 < A 2) : 0 < crossLoss d A := by
  rw [← crossLoss_zero d (A:=0) rfl rfl]
  exact crossLoss_strict d bot_le bot_le k

theorem crossLoss_drop (k : A 0 ≠ ⊤ ∨ A 2 ≠ ⊤) :
    crossLoss d A < ‖entry d‖^2/2 := by
  rw [← crossLoss_top d (A:=fun _ => ⊤) rfl rfl]
  exact crossLoss_strict d le_top le_top
    (k.imp (fun p => lt_top_iff_ne_top.mpr p) (fun p => lt_top_iff_ne_top.mpr p))

theorem crossLoss_bounds (A : Fin 6 → ℝ≥0∞) :
    crossLoss d A ∈ Icc 0 (‖entry d‖^2/2) ∧
    (crossLoss d A = 0 ↔ A 0 = 0 ∧ A 2 = 0) ∧
    (crossLoss d A = ‖entry d‖^2/2 ↔ A 0 = ⊤ ∧ A 2 = ⊤) := by
  have u : 0 ≤ crossLoss d A ∧ (crossLoss d A = 0 ↔ A 0 = 0 ∧ A 2 = 0) := by
    by_cases q : A 0 = 0 ∧ A 2 = 0
    · simp [crossLoss_zero d q.1 q.2,q]
    have z : 0 < crossLoss d A := crossLoss_pos d (by
      by_contra! n;exact q ⟨le_antisymm n.1 bot_le,le_antisymm n.2 bot_le⟩)
    exact ⟨z.le,iff_of_false z.ne' q⟩
  refine ⟨⟨u.1,?_⟩,u.2,?_⟩
  · by_cases q : A 0 = ⊤ ∧ A 2 = ⊤
    · exact (crossLoss_top d q.1 q.2).le
    exact (crossLoss_drop d (not_and_or.mp q)).le
  exact ⟨fun g => by
    by_contra q
    exact (crossLoss_drop d (not_and_or.mp q)).ne g,fun q => crossLoss_top d q.1 q.2⟩

theorem induction_eq_zero_iff (A : Fin 6 → ℝ≥0∞) :
    induction d.profile.data A = 0 ↔ A 0 = 0 ∧ A 2 = 0 := by
  refine ⟨fun z => (crossLoss_bounds d A).2.1.mp ?_,fun h => induction_zero _ h.1 h.2⟩
  simp [crossLoss,z]

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
