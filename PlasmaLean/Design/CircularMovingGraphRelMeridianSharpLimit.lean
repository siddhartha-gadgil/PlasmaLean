/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpDifference

/-! # Semicontinuity of the sharp current magnitude -/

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


theorem TimeControl.difference_bounded (q : TimeControl r M) (m : z ∈ Ioo (-SI.light) SI.light)
    (p : 0 < h) (d : u+h ≤ 10) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 u), ‖|sharpFlux r t z - sharpFlux r (t+h) z| / h‖ ≤ M := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have pt := ht.1.le
  have a := q.estimate z m t ⟨pt,by linarith [ht.2]⟩ (t+h)
    ⟨add_nonneg pt p.le,by linarith [ht.2]⟩ (le_add_of_nonneg_right p.le)
  rw [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos p] at a
  rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) p.le)]
  exact (div_le_iff₀ p).mpr a

theorem TimeControl.difference_meas (q : TimeControl r M) (m : z ∈ Ioo (-SI.light) SI.light)
    (p : 0 < h) (d : u+h ≤ 10) :
    AEStronglyMeasurable (fun t => |sharpFlux r t z - sharpFlux r (t+h) z| / h)
      (volume.restrict (Ioc 0 u)) :=
  (((q.difference_cont m p d).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self).aestronglyMeasurable

theorem TimeControl.difference_continuous (q : TimeControl r M)
    (p : 0 < h) (d : u+h ≤ 10) (m : z ∈ Ioo (-SI.light) SI.light) :
    ContinuousAt (difference r u h) z := by
  have i := Ioo_mem_nhds m.1 m.2
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=fun y t => |sharpFlux r t y - sharpFlux r (t+h) y| / h)
    (f:=fun t => |sharpFlux r t z - sharpFlux r (t+h) z| / h)
    (μ:=volume.restrict (Ioc 0 u)) (l:=𝓝 z) (fun _ => M)
    (Eventually.mono i (fun _ hm => q.difference_meas hm p d))
    (Eventually.mono i (fun _ hm => q.difference_bounded hm p d))
    (integrable_const _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have v := (q.flux t ⟨ht.1.le,by linarith [ht.2]⟩).continuous.continuousAt i
      have w := (q.flux (t+h) ⟨add_nonneg ht.1.le p.le,by linarith [ht.2]⟩).continuous.continuousAt i
      exact ((v.sub w).abs.div_const _).tendsto)

theorem TimeControl.difference_limit (q : TimeControl r M)
    (m : z ∈ Ioo (-SI.light) SI.light) (l : u < 10) :
    Tendsto (fun h => difference r u h z) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc 0 u, |sectionCurrent r z t|)) := by
  have d : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ u+h ≤ 10 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < 10-u by linarith))] with h p e
    exact ⟨p,by linarith [show h < 10-u from e]⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun h t => |sharpFlux r t z - sharpFlux r (t+h) z| / h)
    (f:=fun t => |sectionCurrent r z t|) (fun _ => M)
    (d.mono (fun _ hm => q.difference_meas m hm.1 hm.2))
    (d.mono (fun _ hm => q.difference_bounded m hm.1 hm.2))
    (integrable_const _) ?_
  have sub : Ioc (0:ℝ) u ⊆ Ioo 0 10 := fun _ a => ⟨a.1,a.2.trans_lt l⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (q.law m).derivative] with t ht
  have j := ht.tendsto_slope_zero_right.abs
  rw [abs_neg] at j
  refine j.congr' ?_
  filter_upwards [d] with h dh
  rw [smul_eq_mul,abs_mul,abs_inv,abs_of_pos dh.1,abs_sub_comm,div_eq_inv_mul]

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
