/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorBalance

/-! # Signed normal weight of an ungauged angular detector -/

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

/-- The signed flux factor of the unweighted angular gradient. -/
def normalFlux (Ψ : Space ≃ₜ Space) (j : CurvedFace) (q : AnglePoint) :=
  tubeJac Ψ j (0,q) * ⟪longitudeField (movedPoint Ψ j q),outward Ψ j q⟫

theorem normalFlux_cont (f : PhysicalFace Ψ j)
    (h : ∀ q, movedPoint Ψ j q ∈ domain) : Continuous (normalFlux Ψ j) := by
  have l : Continuous (fun q => longitudeField (movedPoint Ψ j q)) := by
    refine continuous_iff_continuousAt.mpr (fun q => ?_)
    exact (longitude_smooth (h q)).continuousAt.comp (f.reg.point_smooth j).continuous.continuousAt
  exact (f.jac_cont.comp (continuous_const.prodMk continuous_id)).mul
    (l.inner (f.reg.normal_smooth j).continuous.neg)

theorem normalFlux_bound (w : Device τ b) :
    ∃ K ≥ (0:ℝ), (∀ q ∈ angularBox, |normalFlux w.Ψ w.i q| ≤ K) ∧
      (∀ q ∈ angularBox, |normalFlux w.Ψ w.o q| ≤ K) := by
  have i := normalFlux_cont (device_inner w) (fun q => body_axial w.v (inner_body w q))
  have o := normalFlux_cont (device_outer w) (fun q => body_axial w.v (outer_body w q))
  obtain ⟨K,u⟩ := angularBox_compact.exists_bound_of_continuousOn i.continuousOn
  obtain ⟨L,v⟩ := angularBox_compact.exists_bound_of_continuousOn o.continuousOn
  exact ⟨max (max K L) 0,le_max_right _ _,fun q h =>
    (u q h).trans ((le_max_left _ L).trans (le_max_left _ _)),
    fun q h => (v q h).trans ((le_max_right K _).trans (le_max_left _ _))⟩

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

/-- The full gradient correction is purely normal on the two sheets. -/
theorem normal_trace (f : PhysicalFace w.Ψ j)
    (body : ∀ q, movedPoint w.Ψ j q ∈ closure (core w.v.S w.v.w))
    (zero : ∀ q, a.χ (movedPoint w.Ψ j q) = 0) (tr : Tracks w.Ψ j a.A) :
    ∃ β, ∀ q, tubeField w.Ψ j (m.correction p θ a) (0,q) =
      (p.angular β q.2 * normalFlux w.Ψ j q) • outward w.Ψ j q := by
  obtain ⟨β,k⟩ := p.angular_trace f θ
  refine ⟨β,fun q => ?_⟩
  have e : (longitudeField - gradient a.χ) (movedPoint w.Ψ j q) = _ :=
    (a.reference.agrees _ (self_subset_cthickening _ (body q))).1.symm
  rw [tubeField,normalTube_base,correction_sub,Pi.sub_apply,
    ((m.raw_reference p θ).agrees _ (self_subset_cthickening _ (body q))).1,
    ((m.corrected_reference p θ a).agrees _ (self_subset_cthickening _ (body q))).1,
    p.corrected_at θ a.smooth (body_axial w.v (body q)) (zero q),e,tr,
    SectorProfile.raw,k,← smul_sub,sub_sub_cancel,smul_smul,smul_smul,normalFlux,mul_left_comm,mul_assoc]

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
