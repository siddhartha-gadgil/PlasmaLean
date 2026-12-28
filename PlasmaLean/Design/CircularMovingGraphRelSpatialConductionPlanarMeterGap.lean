/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDevice

/-! # Local strong convergence for metered currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}

/-- A local error on the actual kinetic pulse in a frame centered at a
physical point, normalized in the variables of the kinetic equation. -/
def meteredGap (T : ℝ) (J : Set Space) (p u n : Space) (B : ℝ × ℝ → Space) :=
  ∫ t in Ioc 0 T, ∫ x in J, |⟪density r t (x+p),u⟫ - B (t,⟪x,n⟫) 1|

theorem gap_approximation (ten : T ≤ 10) (compact : IsCompact J)
    (p u n : Space) (me : Measurable B)
    (cap : ∃ A, ∀ t ∈ Icc 0 T, ∀ z, ‖B (t,z)‖ ≤ A) :
    Tendsto (fun k => projectedGap (chargeUnit ε) L T J p u n
      (r.run.run (r.run.z k)).f B) atTop (𝓝 (meteredGap r T J p u n B)) := by
  obtain ⟨A,bd⟩ := cap
  let U := densityCap ε par N L * ‖u‖ + A
  let K (k : ℕ) t x := kineticCurrent (chargeUnit ε) L ((r.run.run (r.run.z k)).f t) (x+p)
  let R (t : ℝ) (x : Space) := B (t,⟪x,n⟫) 1
  let F (k : ℕ) (t : ℝ) (x : Space) := |⟪K k t x,u⟫ - R t x|
  let G (t : ℝ) (x : Space) := |⟪density r t (x+p),u⟫ - R t x|
  have full := r.run.sample.mono.tendsto_atTop.eventually r.run.full
  have shift := (measurePreserving_add_right volume p).quasiMeasurePreserving
  have rm : Measurable (Function.uncurry R) :=
    (PiLp.continuous_apply 2 _ 1).measurable.comp (me.comp
      (show Measurable (fun y : ℝ × Space => (y.1,⟪y.2,n⟫)) by fun_prop))
  have good (k : ℕ) (hk : (r.run.run (r.run.z k)).time = 10) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      t ∈ Icc 0 (r.run.run (r.run.z k)).time := by rw [hk]; exact ⟨ht.1.le,ht.2.trans ten⟩
  have bound (k : ℕ) (hk : (r.run.run (r.run.z k)).time = 10) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∀ᵐ x ∂volume.restrict J, ‖F k t x‖ ≤ U := by
    filter_upwards [ae_restrict_of_ae (shift.ae (regularized_le r _ (good k hk t ht)))] with x hx
    unfold F
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    exact add_le_add ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg u)))
      ((PiLp.norm_apply_le _ _).trans (bd t (Ioc_subset_Icc_self ht) _))
  have fin : IntegrableOn (fun _ : Space => U) J := integrableOn_const compact.measure_ne_top
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun k t => ∫ x in J, F k t x) (f := fun t => ∫ x in J, G t x)
    (fun _ => ∫ _ in J, U) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [full] with k hk
    obtain ⟨Y,m,_,eq⟩ := (presented r.run.sample (n := r.run.z k)
      (ten.trans_eq hk.symm) (chargeUnit ε)).shift p
    have m' : Measurable (fun y => ⟪Y y,u⟫) :=
      (show Continuous (fun x : Space => ⟪x,u⟫) by fun_prop).measurable.comp m
    have z : Measurable (Function.uncurry fun t x => |⟪Y (t,x),u⟫ - R t x|) :=
      (m'.sub rm).norm
    have am : Measurable (fun t => ∫ x in J, |⟪Y (t,x),u⟫ - R t x|) :=
      z.stronglyMeasurable.integral_prod_right.measurable
    refine am.aestronglyMeasurable.congr ?_
    filter_upwards [eq] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ht] with x hx
    rw [hx]
  · filter_upwards [full] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact norm_integral_le_of_norm_le fin.integrable (bound k hk t ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ten)) (meter_limit r)] with t ht lim
    refine tendsto_integral_filter_of_dominated_convergence (F := fun k => F k t) (f := G t)
      (fun _ => U) ?_ (full.mono fun k hk => bound k hk t ht) fin.integrable ?_
    · filter_upwards [full] with k hk
      have a : AEStronglyMeasurable (K k t) volume :=
        (kinetic_meas (r.run.sample.cap _ _ (good k hk t ht)) _).comp_quasiMeasurePreserving shift
      have b := rm.comp (show Measurable (fun x : Space => (t,x)) by fun_prop)
      exact ((a.restrict.inner aestronglyMeasurable_const).sub b.aestronglyMeasurable).norm
    filter_upwards [ae_restrict_of_ae (shift.ae lim)] with x hx
    exact ((hx.inner tendsto_const_nhds).sub tendsto_const_nhds).abs

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
