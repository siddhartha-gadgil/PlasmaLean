/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorClosed

/-! # One compact collar for the raw and corrected sector detectors -/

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

/-- A single spatial cutoff suffices for every angular profile at once.
The outer part of its support lies in the undisturbed vacuum. -/
structure BodyMask (w : Device τ b) where
  m : Space → ℝ
  δ : ℝ
  width : 0 < δ
  smooth : ContDiff ℝ 3 m
  compact : HasCompactSupport m
  support : tsupport m ⊆ w.W ∩ domain
  one : ∀ x ∈ cthickening δ (closure (core w.v.S w.v.w)), m =ᶠ[𝓝 x] fun _ => 1

theorem body_mask (w : Device τ b) : Nonempty (BodyMask w) := by
  let K := closure (core w.v.S w.v.w)
  have op : IsOpen (w.W ∩ domain) :=
    w.wall.wall.op.inter (isOpen_lt continuous_const (show Continuous r2 by unfold r2; fun_prop))
  have sub : K ⊆ w.W ∩ domain :=
    fun _ hx => ⟨w.wall.gap hx,body_axial w.v hx⟩
  obtain ⟨δ,pδ,hδ⟩ := w.v.dom.co.exists_cthickening_subset_open op sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 3)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have sk : tsupport χ ⊆ cthickening δ K := by
    unfold tsupport
    rw [supp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  refine ⟨χ,δ/2/2,half_pos (half_pos pδ),by simpa using smooth,
    w.v.dom.co.cthickening.of_isClosed_subset (isClosed_tsupport χ) sk,sk.trans hδ,?_⟩
  intro x hx
  have g : x ∈ thickening (δ/2) K :=
    cthickening_subset_thickening' (half_pos pδ) (half_lt_self (half_pos pδ)) K hx
  filter_upwards [isOpen_thickening.mem_nhds g] with y hy
  exact (one y).mp (thickening_subset_cthickening _ _ hy)

theorem inner_body (w : Device τ b) (q : Plane) :
    movedPoint w.Ψ w.i q ∈ closure (core w.v.S w.v.w) := by
  apply closure_mono w.v.dom.nested
  rw [← w.wall.inner,← w.Ψ.image_closure,w.i.closure_core_eq w.wall.ref.oi]
  exact ⟨_,Or.inr (mem_range_self q),rfl⟩

theorem outer_body (w : Device τ b) (q : Plane) :
    movedPoint w.Ψ w.o q ∈ closure (core w.v.S w.v.w) := by
  rw [← w.wall.outer,← w.Ψ.image_closure,w.o.closure_core_eq w.wall.ref.oo]
  exact ⟨_,Or.inr (mem_range_self q),rfl⟩

namespace BodyMask
variable (m : BodyMask w) (p : SectorProfile ρ) (θ : ℝ) (a : MeridionalForm w)

/-- Compact extension of the ordinary angularly weighted longitude. -/
def raw := m.m • p.raw θ

/-- The exact correction is localized by the same mask. -/
def potential := m.m * p.potential θ a.χ

def corrected := m.raw p θ - gradient (m.potential p θ a)

theorem raw_regular : ContDiff ℝ 2 (m.raw p θ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ domain
  · exact (m.smooth.of_le (by norm_num)).contDiffAt.smul (p.raw_closed θ h).1
  refine (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport m.m from
    fun k => h (m.support k).2)] with y hy
  simp [raw,show m.m y = 0 from hy]

theorem potential_regular : ContDiff ℝ 3 (m.potential p θ a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ domain
  · exact m.smooth.contDiffAt.mul ((p.weight_smooth θ h).mul a.smooth.contDiffAt)
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport m.m from
    fun k => h (m.support k).2)] with y hy
  simp [potential,show m.m y = 0 from hy]

theorem corrected_regular : ContDiff ℝ 2 (m.corrected p θ a) :=
  (m.raw_regular p θ).sub (GraphJet.grad_reg (by norm_num; exact m.potential_regular p θ a))

theorem potential_support : tsupport (m.potential p θ a) ⊆ tsupport m.m :=
  closure_mono (fun x h => fun z => h (by simp [potential,show m.m x = 0 from z]))

theorem corrected_off {x : Space} (h : x ∉ tsupport m.m) : m.corrected p θ a x = 0 := by
  have k : x ∉ tsupport (m.potential p θ a) := fun z => h (m.potential_support p θ a z)
  change m.m x • p.raw θ x - _ = 0
  rw [image_eq_zero_of_notMem_tsupport h,zero_smul,
    gradient,fderiv_of_notMem_tsupport ℝ k,map_zero,sub_zero]

theorem corrected_compact : HasCompactSupport (m.corrected p θ a) :=
  m.compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ h => of_not_not fun k => h (m.corrected_off p θ a k))
      (isClosed_tsupport _))

end BodyMask

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
