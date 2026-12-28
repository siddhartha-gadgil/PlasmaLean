/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpLimit

/-! # Lower semicontinuity on the open band of meridional cuts -/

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


/-- Time integral of the absolute signed current through the specified
section, in coulombs. -/
def prefixLoad (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (T z : ℝ) := ∫ t in Ioc 0 T, |sectionCurrent r z t|

theorem TimeControl.prefix_limit (q : TimeControl r M) (m : z ∈ Ioo (-SI.light) SI.light)
    (ht : T ∈ Ioc (0:ℝ) 10) :
    Tendsto (fun t => prefixLoad r t z) (𝓝[<] T) (𝓝 (prefixLoad r T z)) := by
  have i := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0:ℝ) ≤ 10)).mp (q.law m).integrable.norm
  have ct := intervalIntegral.continuousOn_primitive_Icc i
  simp only [Real.norm_eq_abs,integral_Icc_eq_integral_Ioc] at ct
  have sub : 𝓝[<] T ≤ 𝓝[Icc 0 10] T :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Icc_mem_nhdsLT ht.1) (Icc_subset_Icc_right ht.2)))
  exact (ct T (Ioc_subset_Icc_self ht)).mono_left sub

/-- Moving a cut can lower the integrated magnitude by cancellation.
The magnitude on a prescribed plane cannot exceed all nearby values.
This statement does not require strong traces of kinetic densities. -/
theorem TimeControl.prefix_lowerSemicontinuous (q : TimeControl r M)
    (ht : T ∈ Ioc (0:ℝ) 10) (m : z ∈ Ioo (-SI.light) SI.light) :
    LowerSemicontinuousAt (prefixLoad r T) z := by
  intro k hk
  obtain ⟨u,hu,pu,ut⟩ := (((q.prefix_limit m ht).eventually_const_lt hk).and
    (show ∀ᶠ u in 𝓝[<] T, u ∈ Ioo 0 T from Ioo_mem_nhdsLT ht.1)).exists
  have l := q.difference_limit m (ut.trans_le ht.2)
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ u+h ≤ T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr ut))] with h p d
    exact ⟨p,by linarith [show h < T-u from d]⟩
  obtain ⟨h,d,ph,top⟩ := ((l.eventually_const_lt hu).and small).exists
  have c := q.difference_continuous ph (top.trans ht.2) m
  filter_upwards [c.eventually (lt_mem_nhds d),Ioo_mem_nhds m.1 m.2] with y j my
  exact lt_of_lt_of_le j (q.difference_le my pu.le ph top ht.2)

theorem TimeControl.prefix_recovery (q : TimeControl r M) (ten : T ≤ 10) :
    ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      prefixLoad r T z = ∫ t in Ioc 0 T, ‖amperes r t z‖ := by
  filter_upwards [q.recovery] with z hz
  rw [prefixLoad,setIntegral_congr_set Ioo_ae_eq_Ioc.symm,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ten) hz.2] with t eq
  rw [eq,Real.norm_eq_abs]

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
