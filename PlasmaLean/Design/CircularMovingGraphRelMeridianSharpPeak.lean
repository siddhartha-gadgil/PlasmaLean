/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpReadings

/-! # Instantaneous current and signed transfers over short windows -/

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

/-- Peak current of the canonical representative at interior times.
On the null set where the primitive fails to be differentiable, Lean's
derivative convention assigns the value zero. -/
def Peak (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (z K : ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 10, |sectionCurrent r z t| ≤ K

theorem peak_at (pk : 0 ≤ K) (low : ∀ d > (0:ℝ),
    ∃ᶠ u in 𝓝[>] t, |sharpFlux r t z - sharpFlux r u z| ≤ (K+d)*(u-t)) :
    |sectionCurrent r z t| ≤ K := by
  rw [sectionCurrent,abs_neg]
  by_cases h : DifferentiableAt ℝ (fun s => sharpFlux r s z) t
  · apply le_of_forall_pos_le_add
    intro d pd
    have lim := (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).mono_left (nhdsGT_le_nhdsNE t)
    apply le_of_tendsto_of_frequently lim.abs
    apply ((low d pd).and_eventually self_mem_nhdsWithin).mono
    intro u p
    have l : 0 < u-t := sub_pos.mpr p.2
    rw [slope_def_field,abs_div,abs_of_pos l,div_le_iff₀ l,abs_sub_comm]
    exact p.1
  rw [deriv_zero_of_not_differentiableAt h,abs_zero]
  exact pk

theorem Law.interval_of_ae (law : Law r M z)
    (bd : ∀ᵐ t ∂onPulse, |sectionCurrent r z t| ≤ K)
    (ht : t ∈ Icc (0:ℝ) 10) (hu : u ∈ Icc (0:ℝ) 10) (tu : t ≤ u) :
    |sharpFlux r t z - sharpFlux r u z| ≤ K*(u-t) := by
  have a := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ht.1 hu.2) bd
  simp only [← Real.norm_eq_abs] at a
  have b := norm_setIntegral_le_of_norm_le_const_ae measure_Ioc_lt_top a
  rwa [← intervalIntegral.integral_of_le tu,law.primitive t ht u hu,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr tu),Real.norm_eq_abs] at b

theorem Law.peak_of_ae (law : Law r M z) (pk : 0 ≤ K)
    (bd : ∀ᵐ t ∂onPulse, |sectionCurrent r z t| ≤ K) : Peak r z K := by
  intro t ht
  refine peak_at pk (fun d pd => Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
  have m : u ∈ Icc (0:ℝ) 10 := ⟨ht.1.le.trans hu.1.le,hu.2.le⟩
  exact (law.interval_of_ae bd (Ioo_subset_Icc_self ht) m hu.1.le).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pd.le) (sub_nonneg.mpr hu.1.le))

theorem Peak.ae (p : Peak r z K) :
    ∀ᵐ t ∂onPulse, |sectionCurrent r z t| ≤ K := by
  rw [onPulse,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono p

/-- It is sufficient and necessary to check signed time integrals of
finite-width kinetic readings. Their widths can depend on both endpoints,
and windows accumulating at the initial endpoint suffice. -/
theorem Law.peak_iff (law : Law r M z) (sh : SharpReading r z A) (pk : 0 ≤ K) :
    Peak r z K ↔
      ∀ᵐ t ∂onPulse, ∀ d > (0:ℝ), ∃ᶠ u in 𝓝[>] t, ∃ᶠ b in 𝓝[>] (0:ℝ),
        |Offset.mean (fun y => ∫ s in t..u, amperes r s y) z b| ≤ (K+d)*(u-t) := by
  constructor
  · intro p
    rw [onPulse,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht d pd
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
    have m : u ∈ Icc (0:ℝ) 10 := ⟨ht.1.le.trans hu.1.le,hu.2.le⟩
    have a := law.interval_of_ae p.ae (Ioo_subset_Icc_self ht) m hu.1.le
    obtain ⟨l,e,_⟩ := sh.transfer t (Ioo_subset_Icc_self ht) u m hu.1.le
    rw [e] at l
    have j := a.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right K pd)
      (sub_pos.mpr hu.1))
    exact (l.abs.eventually (gt_mem_nhds j)).frequently.mono fun _ h => le_of_lt h
  intro h
  apply law.peak_of_ae pk
  rw [onPulse,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h ⊢
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with t p ht
  apply peak_at pk
  intro d pd
  apply ((p d pd).and_eventually (Ioo_mem_nhdsGT ht.2)).mono
  rintro u ⟨good,hu⟩
  have m : u ∈ Icc (0:ℝ) 10 := ⟨ht.1.le.trans hu.1.le,hu.2.le⟩
  obtain ⟨l,e,_⟩ := sh.transfer t (Ioo_subset_Icc_self ht) u m hu.1.le
  rw [e] at l
  exact le_of_tendsto_of_frequently l.abs good

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
