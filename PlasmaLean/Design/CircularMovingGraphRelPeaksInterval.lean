/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksNarrow

/-! # Peak control from a uniform family of instantaneous slab estimates -/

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

theorem rate_interval (pb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) (tu : t ≤ u)
    (bound : ∀ s ∈ Icc (0:ℝ) 10, slabRate r z b s ≤ K) :
    (2*b)⁻¹ * (∫ s in Ioc t u, ∫ x in bandBox z b, observation r s x) ≤ K * (u-t) := by
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_ (integrable_const K) ?_).trans_eq ?_
  · exact ae_of_all _ fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact bound s ⟨ht.1.trans hs.1.le,hs.2.trans hu.2⟩
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr tu),smul_eq_mul,mul_comm]

theorem peak_from_rates (he : 0 < ε) (pl : 0 < Λ)
    (law : Law r M (SI.light*z)) (sh : SharpReading r (SI.light*z) A) (pk : 0 ≤ K)
    (pd : 0 < δ)
    (bound : ∀ b ∈ Ioc 0 δ, ∀ t ∈ Icc (0:ℝ) 10, slabRate r z b t ≤ K) :
    Peak r (SI.light*z) (SI.light^2*K) := by
  apply peak_from_slabs he pl law sh pk
  rw [onPulse,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  apply Eventually.frequently
  filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT pd] with b hb
  exact rate_interval hb.1 (Ioo_subset_Icc_self ht) ⟨ht.1.le.trans hu.1.le,hu.2.le⟩
    hu.1.le (bound b hb)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
