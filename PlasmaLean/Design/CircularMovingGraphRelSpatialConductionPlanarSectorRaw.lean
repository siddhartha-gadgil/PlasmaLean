/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCancellation

/-! # The ungauged mean meridional current on the actual physical pulse -/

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
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


namespace BodyMask
variable (m : BodyMask w)

theorem angular_reference : Reference w.v w.W longitudeField m.angularField m.δ := by
  refine ⟨m.angular_smooth,m.compact.smul_right,?_,?_⟩
  · intro z hz
    have k : z ∉ tsupport m.m := fun h => hz (m.support h).1
    rw [angularField,image_eq_zero_of_notMem_tsupport k,zero_smul]
  intro z hz
  have eq : m.angularField =ᶠ[𝓝 z] longitudeField := by
    filter_upwards [m.one z hz] with y h
    rw [angularField,h,one_smul]
  obtain ⟨V,_,sub,_,curl⟩ := longitude_closed
  refine ⟨eq.self_of_nhds,?_⟩
  rw [fieldCurl,eq.fderiv_eq]
  exact curl z (sub (m.inside hz))

theorem angular_trace
    (body : ∀ q, movedPoint w.Ψ j q ∈ closure (core w.v.S w.v.w)) (tr : Tracks w.Ψ j A)
    (q : AnglePoint) :
    tubeField w.Ψ j (m.angularField - A) (0,q) = normalFlux w.Ψ j q • outward w.Ψ j q := by
  rw [tubeField,normalTube_base,Pi.sub_apply,(m.angular_extension (body q)).1,tr,
    sub_sub_cancel,smul_smul,normalFlux]

end BodyMask

theorem Growing.angular_correction (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (m : BodyMask w) (a : MeridionalForm w) :
    ∃ C : ℝ, ∃ g, Reading T C 0
      (fun n t => volumeTest (scale n) (density (r n) t) (m.angularField - a.A)) g := by
  have b := m.angular_reference
  have k := a.reference
  exact ex.no_normal_reading short bd large (b.regular.continuous.sub k.regular.continuous)
    (b.compact.sub k.compact)
    (normalFlux_cont (device_inner w) (fun q => body_axial w.v (inner_body w q)))
    (normalFlux_cont (device_outer w) (fun q => body_axial w.v (outer_body w q)))
    (m.angular_trace (inner_body w) a.inner)
    (m.angular_trace (outer_body w) a.outer)
    (normal_flux_zero w).1 (normal_flux_zero w).2

/-- The compactly supported angular field equals dφ on the full body
and a fixed open collar. No normal correction is used in this reading. -/
theorem Growing.raw_reading (ex : Growing r α M P)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (he : chargeUnit ε ≠ 0) (m : BodyMask w) :
    ∃ C : ℝ, ∃ g, Reading T C (2*π * launchImpulse w x y (chargeUnit ε) 1 0)
      (fun n t => volumeTest (scale n) (density (r n) t) m.angularField) g := by
  obtain ⟨a⟩ := meridional_form w
  obtain ⟨_,_,u⟩ := ex.angular_correction short bd large m a
  have b := m.angular_reference
  have k := a.reference
  obtain ⟨_,_,v⟩ := ex.volume_reading short bd large he k.regular.continuous k.compact
    a.inner a.outer
  have j := u.plus v
  have eq (n : ℕ) (t : ℝ) := volume_test_sub (ex.positive n)
    (density_at (r n) t) (density_le (r n) t)
    (b.regular.continuous.integrable_of_hasCompactSupport b.compact)
    (k.regular.continuous.integrable_of_hasCompactSupport k.compact)
  simp_rw [zero_add,eq,sub_add_cancel] at j
  exact ⟨_,_,j⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
