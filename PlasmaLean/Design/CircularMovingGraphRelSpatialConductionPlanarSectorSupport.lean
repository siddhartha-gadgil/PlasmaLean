/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorDevice

/-! # Physical support about the prescribed longitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial

open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary

variable {τ b ρ θ : ℝ} {w : Device τ b}

theorem alignment_scale (θ : ℝ) {d : ℝ} (hd : 0 < d) (x : Space) :
    alignment θ (d • x) = alignment θ x := by
  have eq : r2 (d • x) = d^2 * r2 x := by
    simp [r2]
    ring
  rw [alignment,eq,sqrt_mul (sq_nonneg d),sqrt_sq hd.le,mul_inv,alignment]
  simp only [PiLp.smul_apply,smul_eq_mul,← mul_assoc]
  field_simp

theorem BodyMask.outside_scaled (m : BodyMask w) (p : SectorProfile ρ)
    (θ : ℝ) (a : MeridionalForm w) (h : 0 < ρ) {Λ : ℝ} (pl : 0 < Λ)
    (x : Space) (k : alignment θ x ≤ 1-ρ) :
    Conduction.scale Λ (m.raw p θ) x = 0 ∧
    m.potential p θ a (Dilation.back Λ x) = 0 ∧
    Conduction.scale Λ (m.corrected p θ a) x = 0 := by
  have eq : alignment θ (Dilation.back Λ x) = alignment θ x :=
    alignment_scale θ (inv_pos.mpr pl) x
  obtain ⟨u,v,z⟩ := m.outside p θ a h _ (eq.trans_le k)
  simp [Conduction.scale,u,v,z]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
