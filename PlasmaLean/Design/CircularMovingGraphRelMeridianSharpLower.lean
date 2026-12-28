/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpSlab

/-! # Prescribed meridional charge bounds from shrinking slabs -/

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

theorem TimeControl.slab_mass (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (ht : T ∈ Ioc (0:ℝ) 10) (inBand : aperture z b ⊆ Ioo (-SI.light) SI.light) :
    IntegrableOn (prefixLoad r T) (aperture z b) ∧
    (∫ y in aperture z b, prefixLoad r T y) ≤
      SI.light^3 * ∫ t in Ioc 0 T, ∫ x in bandBox z b, observation r t x := by
  have j : Integrable (Function.uncurry (fun t y => ‖amperes r t y‖))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (aperture z b))) :=
    (amperes_space_time r he pl (by simp) (Ioc_subset_Icc_self ht)).norm.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have e : prefixLoad r T =ᵐ[volume.restrict (aperture z b)]
      (fun y => ∫ t in Ioc 0 T, ‖amperes r t y‖) := ae_restrict_of_ae_restrict_of_subset inBand (q.prefix_recovery ht.2)
  refine ⟨j.integral_prod_right.congr e.symm,?_⟩
  rw [integral_congr_ae e,←integral_integral_swap j,←integral_const_mul]
  apply integral_mono_ae j.integral_prod_left ((obs_time he pl ht.2 _).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  exact slab_si he pl (Ioc_subset_Icc_self (Ioc_subset_Ioc_right ht.2 m)) _ _

theorem scaled_inside (hz : |z| < 1) : SI.light*z ∈ Ioo (-SI.light) SI.light := by
  rw [mem_Ioo,← abs_lt,abs_mul,abs_of_pos light_pos]
  exact mul_lt_of_lt_one_right light_pos hz

/-- The theoretical section load is bounded by the lower limit of
the scaled full-slab readings. The transverse radius b is in model
coordinates. The remaining area factor is the square of the length unit. -/
theorem TimeControl.lower_limit (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (hz : |z| < 1) (ht : T ∈ Ioc (0:ℝ) 10) {U : ℝ}
    (lo : U < prefixLoad r T (SI.light*z)) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), U ≤
      SI.light^2 * ((2*b)⁻¹ * ∫ t in Ioc 0 T, ∫ x in bandBox z b, observation r t x) := by
  have m := scaled_inside hz
  have k := (lowerSemicontinuousAt_iff.mp (q.prefix_lowerSemicontinuous ht m)) U lo
  have p : ∀ᶠ y in 𝓝 (SI.light*z), y ∈ Ioo (-SI.light) SI.light := Ioo_mem_nhds m.1 m.2
  obtain ⟨d,pd,c⟩ := Metric.eventually_nhds_iff_ball.mp (p.and k)
  have l := light_pos
  filter_upwards [Ioo_mem_nhdsGT (div_pos pd l)] with b hb
  have pb := hb.1
  have h := (lt_div_iff₀' l).mp hb.2
  have a (y) (hy : y ∈ aperture z b) : y ∈ Ioo (-SI.light) SI.light ∧
      U < prefixLoad r T y := by
    apply c
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rw [aperture,mem_Ioo] at hy
    constructor <;> linarith [hy.1,hy.2]
  obtain ⟨i,x⟩ := q.slab_mass he pl ht (z:=z) (b:=b) (fun y hy => (a y hy).1)
  have g : IntegrableOn (fun _ => U) (aperture z b) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have j := (setIntegral_mono_on g i (aperture_meas z b) (fun y hy => (a y hy).2.le)).trans x
  rw [setIntegral_const,aperture_width z pb,smul_eq_mul] at j
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*SI.light*b)).mp
  exact j.trans_eq (by field_simp)

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
