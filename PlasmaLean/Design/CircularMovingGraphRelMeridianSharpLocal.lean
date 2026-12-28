/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpPeak

/-! # From interval slab estimates to the peak of the sharp current -/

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

theorem interval_slab (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10)
    (hu : u ∈ Icc (0:ℝ) 10) (tu : t ≤ u) (pb : 0 < b) (z : ℝ) :
    |Offset.mean (fun y => ∫ s in t..u, amperes r s y) (SI.light*z) (SI.light*b)| ≤
      SI.light^2 * ((2*b)⁻¹ * ∫ s in Ioc t u, ∫ x in bandBox z b, observation r s x) := by
  have j : Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod (volume.restrict (aperture z b))) :=
    (amperes_space_time r he pl ht hu).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have i := (obs_time (r:=r) he pl hu.2 (bandBox z b)).mono_set (Ioc_subset_Ioc_left ht.1)
  have bound : (∫ s in Ioc t u, ∫ y in aperture z b, ‖amperes r s y‖) ≤
      SI.light^3 * ∫ s in Ioc t u, ∫ x in bandBox z b, observation r s x := by
    rw [←integral_const_mul]
    apply integral_mono_ae j.norm.integral_prod_left (i.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact slab_si he pl (Ioc_subset_Icc_self (Ioc_subset_Ioc ht.1 hu.2 hs)) _ _
  have l := light_pos
  simp_rw [Offset.mean,intervalIntegral.integral_of_le tu]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*(SI.light*b)),div_le_iff₀ (by positivity),
    ←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans ?_ (le_trans (integral_integral_swap j.norm).symm.le (bound.trans_eq ?_))
  · exact integral_mono j.integral_prod_right.norm j.norm.integral_prod_right
      (fun _ => norm_integral_le_integral_norm _)
  field_simp

theorem peak_from_slabs (he : 0 < ε) (pl : 0 < Λ)
    (law : Law r M (SI.light*z)) (sh : SharpReading r (SI.light*z) A) (pk : 0 ≤ K)
    (slabs : ∀ᵐ t ∂onPulse, ∃ᶠ u in 𝓝[>] t, ∃ᶠ b in 𝓝[>] (0:ℝ),
      (2*b)⁻¹ * (∫ s in Ioc t u, ∫ x in bandBox z b, observation r s x) ≤ K * (u-t)) :
    Peak r (SI.light*z) (SI.light^2*K) := by
  apply (law.peak_iff sh (mul_nonneg (sq_nonneg _) pk)).mpr
  rw [onPulse,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at slabs ⊢
  filter_upwards [slabs,ae_restrict_mem measurableSet_Ioo] with t v ht d pd
  apply (v.and_eventually (Ioo_mem_nhdsGT ht.2)).mono
  rintro u ⟨k,hu⟩
  have m : u ∈ Icc (0:ℝ) 10 := ⟨ht.1.le.trans hu.1.le,hu.2.le⟩
  have l := light_pos
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  have a : Tendsto (fun b : ℝ => SI.light*b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : Continuous (fun b : ℝ => SI.light*b) := by fun_prop
      simpa only [mul_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact pos.mono fun _ h => mul_pos l h
  by_contra! neg
  obtain ⟨b,q,p,j⟩ := (k.and_eventually (pos.and (a.eventually neg))).exists
  apply j.not_ge
  refine (interval_slab he pl (Ioo_subset_Icc_self ht) m hu.1.le p z).trans ?_
  rw [add_mul,mul_assoc (SI.light^2)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left q (sq_nonneg _))
    (mul_nonneg pd.le (sub_nonneg.mpr hu.1.le))

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
