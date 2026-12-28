/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPackingChain

/-! # A fixed physical width at an arbitrary scale -/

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
theorem Tube.padding {r : ℝ} (pr : 0 < r) (h : Tube D C) (bd : Bornology.IsBounded D) (p : (2*r) ≤ L) :
    volume.real (cthickening r (frontier (Dilation.back L ⁻¹' D))) ≤ (C*(2*r))*L^2 := by
  have pl : 0 < L := by linarith
  have pt : (2*r)/L ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one pl).mpr p⟩
  have sub := cthickening_subset_thickening' (show (0:ℝ) < (2*r) by linarith)
    (show (r:ℝ) < (2*r) by linarith) (frontier (Dilation.back L ⁻¹' D))
  rw [frontier_scale pl] at sub ⊢
  have e := thickening_scale pl (frontier D) ((2*r)/L)
  rw [mul_div_cancel₀ _ pl.ne'] at e
  rw [e] at sub
  have b := (bd.closure.subset (frontier_subset_closure (s:=D))).thickening (δ:=(2*r)/L)
  have s := (b.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  rw [scaled_region pl] at s
  have g := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.layer _ pt)
  rw [ENNReal.toReal_ofReal (mul_nonneg h.nonneg pt.1.le)] at g
  apply (measureReal_mono sub s.measure_lt_top.ne).trans
  rw [volume_scale pl isOpen_thickening.measurableSet]
  refine (mul_le_mul_of_nonneg_left g (pow_nonneg pl.le 3)).trans_eq ?_
  field_simp


end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
