/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakGauge

/-! # A fixed closed meridional test for each device -/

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

variable {τ b : ℝ} {w : Device τ b}

/-- On a fixed neighborhood of the whole launch body the field is
dφ minus an exact form. The potential vanishes on the two interfaces.
The compact extension is supported inside the vessel. -/
structure MeridionalForm (w : Device τ b) where
  A : Space → Space
  χ : Space → ℝ
  δ : ℝ
  width : 0 < δ
  smooth : ContDiff ℝ 3 χ
  compact : HasCompactSupport χ
  zero_inner : ∀ q, χ (movedPoint w.Ψ w.i q) = 0
  zero_outer : ∀ q, χ (movedPoint w.Ψ w.o q) = 0
  reference : Reference w.v w.W (longitudeField - gradient χ) A δ
  inner : Tracks w.Ψ w.i A
  outer : Tracks w.Ψ w.o A

theorem both_gauges (w : Device τ b) :
    ∃ χ : Space → ℝ, ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧
      (∀ q, χ (movedPoint w.Ψ w.i q) = 0) ∧ (∀ q, χ (movedPoint w.Ψ w.o q) = 0) ∧
      Tracks w.Ψ w.i (longitudeField - gradient χ) ∧
      Tracks w.Ψ w.o (longitudeField - gradient χ) := by
  have i := device_inner w
  have o := device_outer w
  obtain ⟨f,a,k,p,z,h⟩ := i.gauge (face_compact o).isClosed (device_disjoint w).symm
  obtain ⟨g,b,l,r,y,j⟩ := o.gauge (face_compact i).isClosed (device_disjoint w)
  have fi (q) : movedPoint w.Ψ w.i q ∉ tsupport g :=
    disjoint_left.mp r (mem_range_self _)
  have go (q) : movedPoint w.Ψ w.o q ∉ tsupport f :=
    disjoint_left.mp p (mem_range_self _)
  have d (x) := fderiv_add (a.differentiable (by norm_num) x) (b.differentiable (by norm_num) x)
  refine ⟨f+g,a.add b,k.add l,fun q => ?_,fun q => ?_,fun q => ?_,fun q => ?_⟩
  · rw [Pi.add_apply,z,image_eq_zero_of_notMem_tsupport (fi q),add_zero]
  · rw [Pi.add_apply,y,image_eq_zero_of_notMem_tsupport (go q),add_zero]
  · refine Eq.trans ?_ (h q)
    rw [Pi.sub_apply,Pi.sub_apply,gradient,d,fderiv_of_notMem_tsupport ℝ (fi q),add_zero]
    rfl
  refine Eq.trans ?_ (j q)
  rw [Pi.sub_apply,Pi.sub_apply,gradient,d,fderiv_of_notMem_tsupport ℝ (go q),zero_add]
  rfl

theorem meridional_form (w : Device τ b) : Nonempty (MeridionalForm w) := by
  obtain ⟨χ,c,k,i,o,m,n⟩ := both_gauges w
  have op : IsOpen (w.W ∩ domain) :=
    w.wall.wall.op.inter (isOpen_lt continuous_const (show Continuous r2 by unfold r2; fun_prop))
  have sub : closure (core w.v.S w.v.w) ⊆ w.W ∩ domain :=
    fun _ hx => ⟨w.wall.gap hx,body_axial w.v hx⟩
  obtain ⟨δ,p,ext⟩ := reference_exists (v := w.v) op inter_subset_left sub
  obtain ⟨A,ref⟩ := ext (longitudeField - gradient χ)
    (fun _ h => (corrected_closed c h.2).1.contDiffWithinAt) (fun _ h => (corrected_closed c h.2).2)
  have a (q) : movedPoint w.Ψ w.i q ∈ closure (core w.v.R w.v.z) := by
    rw [← w.wall.inner,← w.Ψ.image_closure,w.i.closure_core_eq w.wall.ref.oi]
    exact ⟨_,Or.inr (mem_range_self q),rfl⟩
  have b (q) : movedPoint w.Ψ w.o q ∈ closure (core w.v.S w.v.w) := by
    rw [← w.wall.outer,← w.Ψ.image_closure,w.o.closure_core_eq w.wall.ref.oo]
    exact ⟨_,Or.inr (mem_range_self q),rfl⟩
  exact ⟨A,χ,δ,p,c,k,i,o,ref,
    fun q => (ref.agrees _ (self_subset_cthickening _ (closure_mono w.v.dom.nested (a q)))).1.trans (m q),
    fun q => (ref.agrees _ (self_subset_cthickening _ (b q))).1.trans (n q)⟩

theorem MeridionalForm.ready (a : MeridionalForm w) :
    ∀ᶠ Λ in atTop, Probe w.v Λ (Conduction.scale Λ a.A) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),carrier_eventually w.v a.width] with Λ pl h
  exact (a.reference.ready pl h).1

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
