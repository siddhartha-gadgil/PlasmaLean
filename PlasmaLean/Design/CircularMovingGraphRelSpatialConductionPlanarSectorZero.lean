/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorSolenoidal

/-! # Exact cancellation of the geometric normal factor on each closed interface -/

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

private theorem face_flux_zero (f : PhysicalFace w.Ψ j)
    (oi : j.Outward (core j.R j.z)) (axis : Axis.circle 0 ∈ core j.R j.z)
    (ci : IsCompact (closure (core j.R j.z)))
    (sub : w.Ψ '' core j.R j.z ⊆ closure (core w.v.S w.v.w))
    (body : ∀ q, movedPoint w.Ψ j q ∈ closure (core w.v.S w.v.w)) :
    (∫ q, normalFlux w.Ψ j q ∂angles.prod angles) = 0 := by
  obtain ⟨m⟩ := body_mask w
  have z : (∫ x in w.Ψ '' core j.R j.z, fieldDiv m.angularField x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx => (m.angular_extension (sub hx)).2
  rw [w.wall.reg.gauss j oi axis ci (m.angular_smooth.of_le (by norm_num)),movedFlux,
    ← integral_neg] at z
  refine Eq.trans ?_ z
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [normalFlux,f.jac_base,w.wall.reg.flux_eq,
    (m.angular_extension (body q)).1,outward,inner_neg_right,mul_neg]

/-- A uniform angular detector eliminates every normal signal that is
constant on each separate interface, with no relation required between
the inner and outer signals. -/
theorem normal_flux_zero (w : Device τ b) :
    (∫ q, normalFlux w.Ψ w.i q ∂angles.prod angles) = 0 ∧
    (∫ q, normalFlux w.Ψ w.o q ∂angles.prod angles) = 0 := by
  have sub : w.Ψ '' core w.o.R w.o.z ⊆ closure (core w.v.S w.v.w) := by
    rw [w.wall.outer]
    exact subset_closure
  have n : core w.i.R w.i.z ⊆ core w.o.R w.o.z := subset_closure.trans w.wall.ref.nest
  exact ⟨face_flux_zero (device_inner w) w.wall.ref.oi w.wall.axis
    w.wall.ref.dom.ci ((image_mono n).trans sub) (inner_body w),
    face_flux_zero (device_outer w) w.wall.ref.oo (n w.wall.axis)
      w.wall.ref.dom.co sub (outer_body w)⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
