/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionSign

/-! # Strict monotonicity of the Maxwell cross term before averaging -/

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

variable (d : Loaded b W S w Λ) {i : Fin 6}

def pairing (i : Fin 6) (u : ℝ≥0∞) :=
  ⟪entry d,relaxed d.profile.data i u⟫

theorem pairing_cont (i : Fin 6) : Continuous (pairing d i) := by
  have h : pairing d i = fun u => -⟪field v d.width d.length,induced d.profile.data i u⟫ :=
    funext fun u => by rw [pair_induced d i u,neg_neg,pairing]
  rw [h]
  exact (continuous_const.inner (induced_cont _ _)).neg

theorem pairing_zero (i : Fin 6) : pairing d i 0 = 0 := by
  simp [pairing,relaxed,response_zero]

theorem pairing_real (i : Fin 6) (p : 0 ≤ s) :
    pairing d i (ENNReal.ofReal s) = ⟪entry d,Relaxation.response d.profile.data i s⟫ := by
  simp [pairing,relaxed,ENNReal.toReal_ofReal p]

theorem pairing_strict (r : i = 0 ∨ i = 2) : StrictMono (pairing d i) := by
  intro m n k
  have h : m ≠ ⊤ := (lt_of_lt_of_le k le_top).ne
  unfold pairing
  rw [← sub_pos,← inner_sub_right]
  apply (show ∀ {X}, Forward (entry d) X → 0 < ⟪entry d,X⟫ from
    fun {_} => (entry_visible d).strict)
  rw [relaxed,relaxed,ite_eq_right h]
  by_cases j : n = ⊤
  · rw [ite_eq_left j]
    exact dominated_response d r ENNReal.toReal_nonneg
  rw [ite_eq_right j]
  exact response_increase d r ENNReal.toReal_nonneg ((ENNReal.toReal_lt_toReal h j).mpr k)

theorem pairing_pos (r : i = 0 ∨ i = 2) {u : ℝ≥0∞} (p : 0 < u) :
    0 < pairing d i u := (pairing_zero d i).symm.trans_lt (pairing_strict d r p)

theorem pairing_ratio (r : i = 0 ∨ i = 2) (p : 0 < s) (q : s < 1) :
    s * pairing d i 1 < pairing d i (ENNReal.ofReal s) := by
  have k := response_ratio d r zero_lt_one p q
  rw [mul_one,mul_one,inv_one,one_smul] at k
  have v : 0 < ⟪entry d,s⁻¹ • Relaxation.response d.profile.data i s -
      Relaxation.response d.profile.data i 1⟫ := (entry_visible d).strict k
  rw [inner_sub_right,real_inner_smul_right,sub_pos] at v
  rw [pairing_real d i p.le,show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp,
    pairing_real d i zero_le_one]
  exact (lt_inv_mul_iff₀ p).mp v

theorem pairing_lower (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    min 1 s * pairing d i 1 ≤ pairing d i (ENNReal.ofReal s) := by
  rcases le_or_gt 1 s with q|q
  · rw [min_eq_left q,one_mul]
    exact (pairing_strict d r).monotone (by simpa using ENNReal.ofReal_le_ofReal q)
  rw [min_eq_right q.le]
  rcases p.eq_or_lt with a|a
  · simp [← a,pairing_zero]
  exact (pairing_ratio d r a q).le

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
