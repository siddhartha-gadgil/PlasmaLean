/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxFace

/-! # Uniform collar volume control at every nearby meridional edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
local instance (R : ℝ) : IsFiniteMeasure (volume.restrict (normalBox R)) := by
  rw [normalBox_measure]
  infer_instance

variable {R H δ Λ e b B : ℝ}


def Thin (S : Set Space) (Λ b e δ : ℝ) :=
  volume.real (S ∩ edge Λ b e) ≤ Λ^2 * δ

theorem Thin.decrease {S : Set Space} (f : volume S ≠ ⊤) (h : Thin S Λ b e δ)
    {u : ℝ} (i : u ≤ e) : Thin S Λ b u δ :=
  (measureReal_mono (inter_subset_inter_right S (show edge Λ b u ⊆ edge Λ b e from
    fun _ a => le_trans a i)) (measure_ne_top_of_subset inter_subset_left f)).trans h

theorem Thin.union {S U K : Set Space} {l : ℝ} (a : K ⊆ S ∪ U)
    (f : volume (S ∪ U) ≠ ⊤) (h : Thin S Λ b e δ) (h' : Thin U Λ b e l) :
    Thin K Λ b e (δ+l) := by
  unfold Thin
  rw [mul_add]
  refine (measureReal_mono (inter_subset_inter_left _ a)
    (measure_ne_top_of_subset inter_subset_left f)).trans ?_
  rw [union_inter_distrib_right]
  exact (measureReal_union_le _ _).trans (add_le_add h h')

variable {τ b₀ : ℝ} (d : Device τ b₀)

theorem collar_narrow (p : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ δ : ℝ, 0 < δ →
      ∃ e : ℝ, 0 < e ∧ ∀ᶠ Λ : ℝ in atTop, ∀ b : ℝ, |b| ≤ H →
        Thin (collar d.v Λ R) Λ b e δ := by
  have i := device_inner d
  have o := device_outer d
  obtain ⟨h,ph,g⟩ := transversal i
  obtain ⟨k,pk,j⟩ := transversal o
  refine ⟨min h k,lt_min ph pk,?_⟩
  intro δ pd
  obtain ⟨u,pu,v⟩ := small_edge i g p (half_pos pd)
  obtain ⟨w,pw,z⟩ := small_edge o j p (half_pos pd)
  refine ⟨min u w,lt_min pu pw,?_⟩
  filter_upwards [v,z,eventually_gt_atTop (0:ℝ)] with Λ V Z pl b hb
  have a := i.compact_band Λ R
  have f := o.compact_band Λ R
  have r : Thin (sheetBand d.Ψ d.i Λ R) Λ b u (δ/2) := V b (le_min_iff.mp hb).1
  have s : Thin (sheetBand d.Ψ d.o Λ R) Λ b w (δ/2) := Z b (le_min_iff.mp hb).2
  simpa only [add_halves] using
    Thin.union (collar_in_bands d pl R) (a.union f).measure_ne_top
      (r.decrease a.measure_ne_top (min_le_left u w))
      (s.decrease f.measure_ne_top (min_le_right u w))

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
