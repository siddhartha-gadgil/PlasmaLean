/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubePair

/-! # Current support on the physical source bands -/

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

open Forms PolynomialField Vacuum Design.RationalStellarator Rotation
open scoped NNReal

variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}

open PhaseData GraphMetric.Dilation MeteredRun

variable {τ b Λ : ℝ}

theorem scaled_band (pl : 0 < Λ) (R : ℝ) :
    sheetBand Ψ j Λ R =
      Dilation.back Λ ⁻¹' cthickening (R/Λ) (range (movedPoint Ψ j)) := by
  rw [← Operation.closed_scale pl,← scaled_region pl,mul_div_cancel₀ _ pl.ne',
    ← range_comp]
  rfl

theorem collar_in_bands (w : Device τ b) (pl : 0 < Λ) (R : ℝ) :
    collar w.v Λ R ⊆ sheetBand w.Ψ w.i Λ R ∪ sheetBand w.Ψ w.o Λ R := by
  have i := component_frontier w.v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed
    (Axis.circle 0)
  have o := component_frontier w.v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed
    (Axis.circle 0)
  rw [collar,Cuts.frontier_scale pl,Cuts.frontier_scale pl,← preimage_union,
    scaled_band pl,scaled_band pl,← preimage_union,← cthickening_union,
    ← Operation.closed_scale pl,mul_div_cancel₀ _ pl.ne',w.wall.first,w.wall.last]
  exact cthickening_subset_of_subset R (preimage_mono (union_subset_union i o))

theorem face_compact (a : PhysicalFace Ψ j) : IsCompact (range (movedPoint Ψ j)) := by
  simpa only [one_smul] using a.compact_face 1

theorem device_disjoint (w : Device τ b) :
    Disjoint (range (movedPoint w.Ψ w.i)) (range (movedPoint w.Ψ w.o)) := by
  rw [disjoint_left]
  rintro _ ⟨q,rfl⟩ ⟨p,h⟩
  have a : w.i.toTestFace.map q ∈ closure (core w.i.R w.i.z) := by
    rw [w.i.closure_core_eq w.wall.ref.oi]
    exact Or.inr (mem_range_self _)
  have m := w.wall.ref.nest a
  have e := w.Ψ.injective h
  rw [← e] at m
  exact pathComponentIn_subset m (mem_range_self _)

theorem bands_disjoint (w : Device τ b) (R : ℝ) :
    ∀ᶠ Λ in atTop, Disjoint (sheetBand w.Ψ w.i Λ R) (sheetBand w.Ψ w.o Λ R) := by
  obtain ⟨δ,d,h⟩ := (device_disjoint w).exists_cthickenings
    (face_compact (device_inner w)) (face_compact (device_outer w)).isClosed
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (R/δ)] with Λ pl p
  have l : R/Λ ≤ δ := by
    rw [div_le_iff₀ pl,mul_comm]
    exact ((div_lt_iff₀ d).mp p).le
  rw [scaled_band pl,scaled_band pl]
  exact Disjoint.preimage _ (h.mono (cthickening_mono l _) (cthickening_mono l _))

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
local instance (R : ℝ) : IsFiniteMeasure (volume.restrict (normalBox R)) := by
  rw [normalBox_measure]
  infer_instance

theorem PhysicalFace.band_volume (a : PhysicalFace Ψ j) (p : 0 ≤ R) :
    ∃ M ≥ (0:ℝ), ∀ᶠ Λ in atTop, volume.real (sheetBand Ψ j Λ R) ≤ Λ^2 * M := by
  have k : IsCompact (Icc (-1:ℝ) 1 ×ˢ angularCell) := isCompact_Icc.prod angularBox_compact
  obtain ⟨B,bd⟩ := k.exists_bound_of_continuousOn a.jac_cont.continuousOn
  refine ⟨|B| * (volume.restrict (normalBox R)).real univ,by positivity,?_⟩
  filter_upwards [a.coarea p,eventually_gt_atTop (0:ℝ),eventually_ge_atTop R] with Λ eq pl l
  have v := eq (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at v
  rw [v]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [ae_restrict_mem (normalBox_meas R)] with z hz
  have e : |z.1/Λ| ≤ 1 := by
    rw [abs_div,abs_of_pos pl,div_le_iff₀ pl,one_mul]
    exact (abs_le.mpr hz.1).trans l
  exact (bd (z.1/Λ,z.2) ⟨abs_le.mp e,turnBox_sub hz.2⟩).trans (le_abs_self _)

theorem collar_volume (w : Device τ b) (p : 0 ≤ R) :
    ∃ M ≥ (0:ℝ), ∀ᶠ Λ in atTop, volume.real (collar w.v Λ R) ≤ Λ^2 * M := by
  obtain ⟨U,pu,i⟩ := (device_inner w).band_volume p
  obtain ⟨V,pv,o⟩ := (device_outer w).band_volume p
  refine ⟨U+V,add_nonneg pu pv,?_⟩
  filter_upwards [i,o,eventually_gt_atTop (0:ℝ)] with Λ hi ho pl
  have c := ((device_inner w).compact_band Λ R).union ((device_outer w).compact_band Λ R)
  rw [mul_add]
  exact (measureReal_mono (collar_in_bands w pl R) c.measure_ne_top).trans
    ((measureReal_union_le _ _).trans (add_le_add hi ho))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
