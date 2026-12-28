/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripCrossings

/-! # A uniform estimate for net export in terms of boundary area -/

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
open scoped ContDiff ENNReal


namespace Grey


open Bath Aperture

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L C h t : ℝ} {D : Set Space} (r : Regime m S R L)
include r

/-- The time-varying isotropic background cancels. R is the bound
on deviation from that background, rather than the full intensity. -/
theorem outward_bound (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (ht : t ∈ Icc (0:ℝ) 10) :
    |m.outward D (S 0) 0 t| ≤ 4*R*t*C*SI.light := by
  have e := m.outward_limit reg.op.measurableSet reg.bd (S 0) 0 t
  apply le_of_tendsto ((e.mono_left (nhdsGT_le_nhdsNE 0)).abs)
  have pos : 0 < 2*SI.light := mul_pos two_pos light_pos
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (one_div_pos.mpr pos)] with h hh
  have le := (lt_div_iff₀ pos).mp hh.2
  have small : 2*SI.light*h ≤ 1 := (mul_comm _ _).trans_le le.le
  rw [abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1]
  have w : ∀ᵐ n ∂isotropic, ‖m.crossing D (S 0) 0 t h n‖ ≤ 4*R*t*C*SI.light*h :=
    .of_forall fun n => by rw [Real.norm_eq_abs]; exact r.strip_crossing reg pc k ht hh.1 small n
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const w

theorem area (reg : Cuts.Regular D) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (0:ℝ) 10, |m.outward D (S 0) 0 t| ≤ K*R*t := by
  obtain ⟨C,pc,k⟩ := reg.layer
  refine ⟨4*C*SI.light,mul_pos (mul_pos (by norm_num) pc) light_pos,?_⟩
  exact fun _ ht => (r.outward_bound reg pc k ht).trans_eq (by ring)

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
