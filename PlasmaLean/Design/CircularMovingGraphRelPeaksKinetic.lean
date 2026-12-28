/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksOffsets

/-! # Instantaneous bounds for kinetic sections at almost every offset -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

variable {K A : ℝ}

variable {δ ρ B η : ℝ} {κ : ℝ≥0}

/-- Fix any time, even launch or shutdown. The exceptional offsets for
the actual kinetic slice can depend on that time. -/
theorem kinetic_from_rates (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Icc (0:ℝ) 10) (pd : 0 < δ)
    (bound : ∀ b ∈ Ioc 0 δ, ∀ z : ℝ, |z| ≤ 1 → slabRate r z b t ≤ K) :
    ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light), |amperes r t z| ≤ SI.light^2*K := by
  have a := _root_.LocallyIntegrable.ae_hasDerivAt_integral
    (amperes_integrable r he pl ht).norm.locallyIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae a] with z hz d
  rw [← Real.norm_eq_abs]
  apply le_of_tendsto (d z).tendsto_slope_zero_right
  have c := light_pos
  have b : 0 < min (SI.light-z) (2*SI.light*δ) := lt_min (sub_pos.mpr hz.2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT b] with h hh
  obtain ⟨l,v⟩ := lt_min_iff.mp hh.2
  have k : z < z+h := lt_add_of_pos_right _ hh.1
  have q := nearby_offsets he pl ht bound hz.1 (by linarith : z+h < SI.light) k
    (by linarith)
  rw [intervalIntegral.integral_same,sub_zero,smul_eq_mul,← div_eq_inv_mul,
    div_le_iff₀ hh.1,intervalIntegral.integral_of_le k.le]
  simpa only [add_sub_cancel_left] using q

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
