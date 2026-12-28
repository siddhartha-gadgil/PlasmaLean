/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityShapeBands

/-! # Quadratic surface costs for diagnostic cuts and sheets together -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
variable {A O E B D S T U : Set Space} {L C K M t : ℝ}


/-- All boundary layers are counted on both sides. -/
theorem Tube.cost (h : Tube D C) (bd : Bornology.IsBounded D) (p : 15 ≤ L) :
    volume.real (cthickening 14 (frontier (Dilation.back L ⁻¹' D))) ≤ (C*15)*L^2 := by
  have pl : 0 < L := by linarith
  have pt : 15/L ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one pl).mpr p⟩
  have sub := cthickening_subset_thickening' (show (0:ℝ) < 15 by norm_num)
    (show (14:ℝ) < 15 by norm_num) (frontier (Dilation.back L ⁻¹' D))
  rw [frontier_scale pl] at sub ⊢
  have e := thickening_scale pl (frontier D) (15/L)
  rw [mul_div_cancel₀ _ pl.ne'] at e
  rw [e] at sub
  have b := (bd.closure.subset (frontier_subset_closure (s:=D))).thickening (δ:=15/L)
  have s := (b.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  rw [scaled_region pl] at s
  have g := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.layer _ pt)
  rw [ENNReal.toReal_ofReal (mul_nonneg h.nonneg pt.1.le)] at g
  apply (measureReal_mono sub s.measure_lt_top.ne).trans
  rw [volume_scale pl isOpen_thickening.measurableSet]
  refine (mul_le_mul_of_nonneg_left g (pow_nonneg pl.le 3)).trans_eq ?_
  field_simp

def seam (A O D : Set Space) := frontier A ∪ frontier O ∪ frontier D

theorem seam_bounded (ao : A ⊆ O) (do' : D ⊆ O) (o : Bornology.IsBounded O) :
    Bornology.IsBounded (seam A O D) :=
  o.closure.subset (union_subset
    (union_subset (frontier_subset_closure.trans (closure_mono ao)) frontier_subset_closure)
    (frontier_subset_closure.trans (closure_mono do')))

theorem seam_cost (a : Tube A C) (o : Tube O K) (d : Tube D M)
    (ao : A ⊆ O) (do' : D ⊆ O) (bo : Bornology.IsBounded O) (p : 15 ≤ L) :
    packing (cthickening 14 (seam (Dilation.back L ⁻¹' A) (Dilation.back L ⁻¹' O)
        (Dilation.back L ⁻¹' D))) ≤
      ((C*15 + K*15 + M*15) / volume.real (ball (0:Space) (1/4))) * L^2 := by
  rw [packing,seam,cthickening_union,cthickening_union,div_mul_eq_mul_div,add_mul,add_mul]
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  exact (measureReal_union_le ..).trans (add_le_add
    ((measureReal_union_le ..).trans (add_le_add (a.cost (bo.subset ao) p) (o.cost bo p)))
    (d.cost (bo.subset do') p))

theorem barrier_pack (bd : Bornology.IsBounded E) :
    ∃ F, Cover (cthickening 14 E) (cthickening 14 E \ cthickening 13 E) F := by
  apply pack bd.cthickening.measure_lt_top.ne
  intro b hb z hz
  have a : b ∈ cthickening 13 E := by_contra fun h => hb.2 ⟨hb.1,h⟩
  have g : z ∈ cthickening 1 (cthickening 13 E) :=
    mem_cthickening_of_dist_le _ b _ _ a (mem_ball.mp hz).le
  have h := cthickening_cthickening_subset (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 13) _ g
  rw [show (1:ℝ)+13 = 14 by norm_num] at h
  exact h

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
