/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicPath

/-! # Removing the loss shift on a homogeneous collision orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


variable {T ρ : ℝ} {G : ℝ → Cell → Cell} {u : Cell}
    {V : ℝ → Cell} {K : ℝ≥0}

theorem derivative (h : Solves still ρ G u T V) (g : Gain G K T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt V (G t (V t) - ρ • V t) t := by
  let y := fun s => carry still ρ s 0 (V s)
  let f := fun s => moving still ρ G s (y s)
  have j : Mild.Path (moving still ρ G) u T y := h.path g stays
  have d : Continuous f := (g.moving stays ρ).along j.cont
  have dy : HasDerivAt y (f t) t := by
    have a := intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable (μ:=volume) 0 t)
      (d.stronglyMeasurableAtFilter _ _) d.continuousAt
    refine (a.const_add u).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [j.equation s (Ioo_subset_Icc_self hs),ODE.picard_apply]
  have r (s : ℝ) : WaveZone.survival ρ s 0 • y s = V s := by
    change carry still ρ 0 s (carry still ρ s 0 (V s)) = _
    rw [stays.carry_chain,stays.carry_unit]
  have df : WaveZone.survival ρ t 0 • f t = G t (V t) := by
    change carry still ρ 0 t (carry still ρ t 0 (G t (WaveZone.survival ρ t 0 • y t))) = _
    rw [r,stays.carry_chain,stays.carry_unit]
  have b : HasDerivAt (fun x => WaveZone.survival ρ x 0)
      (-(ρ * WaveZone.survival ρ t 0)) t := by
    unfold WaveZone.survival
    convert (((hasDerivAt_id' t).const_sub 0).const_mul ρ).exp using 1
    ring
  have a := b.smul dy
  rw [df,neg_smul,mul_smul,r,← sub_eq_add_neg] at a
  exact a.congr_of_eventuallyEq (Eventually.of_forall fun s => (r s).symm)

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
