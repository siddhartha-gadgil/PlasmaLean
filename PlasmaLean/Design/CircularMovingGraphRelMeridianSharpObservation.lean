/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpSemicontinuity

/-! # SI units and the estimate on a transverse slab -/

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

/-- Closed slab in model position coordinates. -/
def bandBox (z b : ℝ) := {x : Space | |x 1-z| ≤ b}

theorem bandBox_meas (z b : ℝ) : MeasurableSet (bandBox z b) :=
  measurableSet_le (by fun_prop) measurable_const

def aperture (z b : ℝ) := Ioo (SI.light*z - SI.light*b) (SI.light*z + SI.light*b)

theorem obs_eq (he : 0 < ε) (t : ℝ) (x : Space) :
    observation r t x = |((ε * electricUnit ε) • density r t x) 1| := by
  rw [observation,density_restore r he,Spatial.back,inv_smul_smul₀ light_pos.ne']

theorem obs_meas (he : 0 < ε) :
    StronglyMeasurable (Function.uncurry (observation r)) := by
  change StronglyMeasurable (fun y : ℝ × Space => observation r y.1 y.2)
  simp_rw [obs_eq he]
  have c : Continuous (fun x : Space => |((ε * electricUnit ε) • x) 1|) := by fun_prop
  exact c.comp_stronglyMeasurable (density_meas r).stronglyMeasurable

theorem obs_int (he : 0 < ε) (t : ℝ) : Integrable (observation r t) := by
  have j : StronglyMeasurable (observation r t) :=
    (obs_meas (r:=r) he).comp_measurable (measurable_const.prodMk measurable_id)
  refine ((Transit.count_int r t).const_mul carrierSI).mono' j.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (abs_nonneg _)).le.trans
    (observation_bound r t x)

theorem obs_time (he : 0 < ε) (pl : 0 < Λ) (ten : T ≤ 10) (K : Set Space) :
    IntegrableOn (fun t => ∫ x in K, observation r t x) (Ioc 0 T) := by
  let Y := MeteredRun.collar w.v Λ 13
  have f : IsCompact Y := MeteredRun.collar_compact _ pl _
  let B := ‖ε * electricUnit ε‖ * densityCap ε par N L
  have j : Integrable (Y.indicator (fun _ => B)) :=
    (integrable_indicator_iff f.measurableSet).mpr (integrableOn_const f.measure_ne_top)
  have k := (obs_meas (r:=r) he).integral_prod_right' (ν:=volume.restrict K)
  refine (integrable_const (∫ x, Y.indicator (fun _ => B) x)).mono'
    k.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (norm_integral_le_of_norm_le j.restrict ?_).trans (setIntegral_le_integral j ?_)
  · filter_upwards [ae_restrict_of_ae (density_off r ⟨ht.1.le,ht.2.trans ten⟩)]
      with x h
    rw [obs_eq he]
    by_cases hx : x ∈ Y
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (abs_nonneg _),←Real.norm_eq_abs]
      refine (PiLp.norm_apply_le _ _).trans ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (density_le r t x) (norm_nonneg _)
    rw [indicator_of_notMem hx,h hx,smul_zero,PiLp.zero_apply,abs_zero,norm_zero]
  have bd : 0 ≤ B := mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (density_le r t 0))
  exact ae_of_all _ (fun _ => indicator_nonneg (fun _ _ => bd) _)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
