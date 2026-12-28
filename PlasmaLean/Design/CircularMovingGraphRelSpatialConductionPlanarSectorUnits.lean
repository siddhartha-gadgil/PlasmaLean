/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRaw

/-! # Exactly normalized azimuthal current in amperes -/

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
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

/-- The unit-period longitude form on all of space, using Lean's zero
value for the inverse at the axis. The plasma stays away from the axis. -/
def angularUnit : Space → Space := (2*π)⁻¹ • longitudeField

namespace BodyMask
variable (m : BodyMask w)

def meanField := (2*π)⁻¹ • m.angularField

theorem mean_reference : Reference w.v w.W angularUnit m.meanField m.δ := by
  have b := m.angular_reference
  refine ⟨contDiff_const.smul b.regular,b.compact.smul_left,?_,?_⟩
  · intro x hx
    rw [meanField,Pi.smul_apply,b.supp _ hx,smul_zero]
  intro x hx
  obtain ⟨eq,h⟩ := b.agrees x hx
  rw [meanField,angularUnit,Pi.smul_apply,Pi.smul_apply,eq,fieldCurl,
    fderiv_const_smul_field,Pi.smul_apply,CylAlgebra.curlOp_smul,← fieldCurl,h,smul_zero]
  exact ⟨rfl,rfl⟩

theorem mean_ready :
    ∀ᶠ Λ in atTop, Probe w.v Λ (Conduction.scale Λ m.meanField) ∧
      EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),carrier_eventually w.v m.width] with Λ pl h
  exact m.mean_reference.ready pl h

theorem unmasked_current (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (pe : 0 < ε) (pl : 0 < Λ)
    (k : EqOn (Conduction.scale Λ m.meanField) (Conduction.scale Λ angularUnit) (carrier w.v Λ))
    {t : ℝ} (ht : t ∈ Icc 0 10) : currentSI r m.meanField t = currentSI r angularUnit t := by
  rw [current_restore r pe,current_restore r pe,current,current]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [density_off r ht] with z h
  by_cases v : z ∈ MeteredRun.collar w.v Λ 13
  · have sub : MeteredRun.collar w.v Λ 13 ⊆ carrier w.v Λ :=
      (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _).trans (carrier_contains w.v pl)
    rw [k (sub v)]
  rw [h v,inner_zero_left,inner_zero_left]

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
