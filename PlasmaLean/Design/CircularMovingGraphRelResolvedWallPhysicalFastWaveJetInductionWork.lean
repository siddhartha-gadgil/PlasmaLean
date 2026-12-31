/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionPairing

/-! # Delay-weighted work against the initial magnetic field -/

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

open Spectral.Full (stage decode stage_decode)

variable (d : Loaded b W S w Λ) {A B : Fin 6 → ℝ≥0∞}

/-- Negative coefficient of the pairing of the magnetic increment
with the initial self-field. -/
def crossLoss (A : Fin 6 → ℝ≥0∞) :=
  -⟪field v d.width d.length,induction d.profile.data A⟫

theorem crossLoss_cont : Continuous (crossLoss d) :=
  (continuous_const.inner (induction_cont _)).neg

theorem crossLoss_zero (p : A 0 = 0) (q : A 2 = 0) : crossLoss d A = 0 := by
  rw [crossLoss,induction_zero _ p q,inner_zero_right,neg_zero]

theorem crossLoss_top (p : A 0 = ⊤) (q : A 2 = ⊤) :
    crossLoss d A = ‖entry d‖^2/2 := by
  obtain ⟨V,g⟩ := entry_graph d
  have h : Graph (field v d.width d.length) (entry d) := (launch_graph d).choose_spec.1
  rw [crossLoss,induction_top _ p q,summed d g,real_inner_smul_right,graph_pair h g,
    real_inner_self_eq_norm_sq]
  ring

def delayed (A : Fin 6 → ℝ≥0∞) (s : ℝ) :=
  (1-s) * (pairing d 0 (stage (decode A) s 0) + pairing d 2 (stage (decode A) s 2))

theorem delayed_cont (A : Fin 6 → ℝ≥0∞) : Continuous (delayed d A) := by
  have h (i : Fin 6) := (pairing_cont d i).comp
    ((continuous_apply i).comp (Spectral.Full.stage_cont (decode A)))
  exact (continuous_const.sub continuous_id).mul ((h 0).add (h 2))

theorem delayed_eq (A : Fin 6 → ℝ≥0∞) (p : 0 < s) :
    delayed d A s = (1-s) * (pairing d 0 (ENNReal.ofReal s * A 0) +
      pairing d 2 (ENNReal.ofReal s * A 2)) := by
  rw [delayed,stage_decode p,stage_decode p,mul_comm (A 0),mul_comm (A 2)]

theorem crossLoss_formula (A : Fin 6 → ℝ≥0∞) :
    crossLoss d A = ∫ s in Ioc (0:ℝ) 1, delayed d A s := by
  have i : IntegrableOn (lag d.profile.data A) (Ioc (0:ℝ) 1) :=
    (lag_cont _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [crossLoss,induction,← integral_inner i,← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [lag,dipoleCurl,real_inner_smul_right,inner_add_right,
    pair_induced d,pair_induced d,delayed,pairing,pairing]
  ring

theorem delayed_strict (a : A 0 ≤ B 0) (b : A 2 ≤ B 2)
    (k : A 0 < B 0 ∨ A 2 < B 2) (p : s ∈ Ioo (0:ℝ) 1) :
    delayed d A s < delayed d B s := by
  rw [delayed_eq d A p.1,delayed_eq d B p.1]
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr p.2)
  have u := pairing_strict d (.inl rfl)
  have v := pairing_strict d (.inr rfl)
  rcases k with h|h
  · exact add_lt_add_of_lt_of_le (u (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr p.1).ne'
      ENNReal.ofReal_ne_top h)) (v.monotone (mul_le_mul_of_nonneg_left b bot_le))
  exact add_lt_add_of_le_of_lt (u.monotone (mul_le_mul_of_nonneg_left a bot_le))
    (v (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr p.1).ne' ENNReal.ofReal_ne_top h))

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
