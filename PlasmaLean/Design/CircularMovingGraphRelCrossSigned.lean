/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossIntegrate

/-! # Recover signed export from independent inward and outward readings -/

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

variable {m : Medium} {S : ℝ → ℝ} {R L C t b : ℝ} {D : Set Space} (r : Regime m S R L)
include r

variable (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (hb : b ∈ Icc 0 (S 0)) (ht : t ∈ Icc (0:ℝ) 10)

include pc k hb ht

theorem side_integrable (out : Bool) (md : MeasurableSet D)
    {h : ℝ} (ph : 0 < h) (hs : 2*SI.light*h ≤ 1) :
    Integrable (m.sideRate D b t out h) isotropic := by
  refine Integrable.of_bound (m.side_measurable md b t out h).aestronglyMeasurable
    ((L+R)*t*C*(2*SI.light)) (.of_forall fun n => ?_)
  obtain ⟨p,a⟩ := r.side_bound pc k hb ht out ph hs n
  rwa [Real.norm_of_nonneg p]

include reg

theorem gross_bound (out : Bool) : m.grossFlux D b t out ∈ Icc 0 ((L+R)*t*C*(2*SI.light)) := by
  have a (n) := (r.ray_limit reg pc k hb ht out n).2
  refine ⟨integral_nonneg (fun n => (a n).1),?_⟩
  have z : ∀ᵐ n ∂isotropic, ‖m.rayFlux D b t out n‖ ≤ (L+R)*t*C*(2*SI.light) :=
    .of_forall fun n => by rw [Real.norm_of_nonneg (a n).1]; exact (a n).2
  apply (le_abs_self _).trans
  simpa [Medium.grossFlux,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const z

/-- Taking the two positive limits separately does not change the
signed flux in the volume energy identity. -/
theorem gross_difference :
    m.grossFlux D b t true - m.grossFlux D b t false = m.outward D b 0 t := by
  have d := (r.gross_limit reg pc k hb ht true).sub (r.gross_limit reg pc k hb ht false)
  have l := (m.outward_limit reg.op.measurableSet reg.bd b 0 t).mono_left (nhdsGT_le_nhdsNE 0)
  apply tendsto_nhds_unique d
  apply l.congr'
  filter_upwards [(nhdsGT_basis 0).mem_of_mem (one_div_pos.mpr (mul_pos two_pos light_pos))]
    with h hh
  have small := ((lt_div_iff₀' (mul_pos two_pos light_pos)).mp hh.2).le
  have i (o) := r.side_integrable pc k hb ht o reg.op.measurableSet hh.1 small
  rw [← integral_sub (i true) (i false),← integral_div]
  apply integral_congr_ae
  filter_upwards with n
  rw [Medium.sideRate,Medium.sideRate,← sub_div]
  rfl

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
