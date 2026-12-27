/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTrace

/-! # Thin slab control of noncharacteristic kinetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff

variable {x : Space} {T v δ h : ℝ} {U G : Space × ℝ → ℝ} {F : Space × ℝ → Space}
  {ψ : ℝ → ℝ}

variable {W : Space × ℝ → ℝ} {R B : ℝ} {g : ℝ × ℝ → ℝ}

theorem side_mass (m : Integrable W (cylinder x T)) :
    (∫ t, side x T W t) = ∫ q, W q ∂cylinder x T := by
  rw [show (∫ t, side x T W t) = ∫ q, sheet x T W q from
    (integral_prod_symm _ (sheet_integrable m)).symm]
  unfold cylinder
  rw [Measure.prod_restrict,← integral_indicator (measurableSet_closedBall.prod measurableSet_Ioc)]
  exact (shear_preserve x).integral_comp' _

theorem side_source (pb : 0 ≤ B) (b : ∀ᵐ q ∂cylinder x T, |G q| ≤ B) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      side x T (fun q => |G q|) t ≤ volume.real (ball x T)*B := by
  filter_upwards [retime b,ae_restrict_mem measurableSet_Icc] with t u ht
  rw [side_eq ht.2]
  have j : IntegrableOn (fun _ => B) (ball x t) :=
    integrableOn_const measure_ball_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) j u).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (ball_subset_ball ht.2) measure_ball_lt_top.ne) pb

def flatCost (T R : ℝ) (g : ℝ × ℝ → ℝ) :=
  2*π*T*(∫ q in Icc 0 T ×ˢ Icc (-R) R, |g q|)

theorem side_comparison (m : Integrable W (cylinder x T))
    (p : ∀ q, 0 ≤ U q) (hz : |x 2|+T ≤ R)
    (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R))
    (j : ∀ t ∈ Icc 0 T, Integrable (plane g x t))
    (cmp : ∀ᵐ q ∂cylinder x T, U q ≤ W q + g (q.2,q.1 2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      side x T U t ≤ side x T W t + flatCost T R g := by
  filter_upwards [side_int m,retime cmp,ae_restrict_mem measurableSet_Icc] with t i a ht
  have r := replacement (j t ht) ht.2 ((add_le_add_right ht.2 _).trans hz) (ht.1.trans ht.2) ig
  have l := (integrable_indicator_iff measurableSet_ball).mp (j t ht)
  rw [side_eq ht.2,side_eq ht.2]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => p _) (i.add l) a).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i l]
  exact add_le_add le_rfl r

theorem Inputs.thin_bulk (r : Inputs x T v U F 0 G) (hv : v < 1)
    (ph : 0 < h) (pv : 0 ≤ v) (pt : 0 ≤ T)
    (pb : 0 ≤ B) (b : ∀ᵐ q ∂cylinder x T, |G q| ≤ B)
    (m : Integrable W (cylinder x T)) (pw : ∀ q, 0 ≤ W q) (hz : |x 2|+T ≤ R)
    (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R))
    (j : ∀ t ∈ Icc 0 T, Integrable (plane g x t))
    (cmp : ∀ᵐ q ∂cylinder x T, U q ≤ W q + g (q.2,q.1 2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (1-v) * side x T U t ≤
      (1+v)*((∫ q, W q ∂cylinder x T)/h + flatCost T R g) + h*(volume.real (ball x T)*B) := by
  have pc : 0 ≤ flatCost T R g := mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
  have di : Integrable (side x T W) :=
    Integrable.integral_prod_right (μ := volume) (ν := volume) (sheet_integrable m)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    r.thin hv ph pv pc (mul_nonneg measureReal_nonneg pb) di (ae_of_all _ (side_nonneg pw _ _))
      (side_comparison m r.pos hz ig j cmp) (side_source pb b)] with t ht k
  rw [side_eq ht.2]
  refine k.trans_eq ?_
  rw [thinCost,side_mass m]
  field_simp

/-- Strong bulk convergence to planar data upgrades to lateral control:
only the *boundedness*, not smallness, of the source for a fixed planar
approximation enters. The slab thickness h may be chosen after B. -/
theorem Inputs.thin_upgrade (r : Inputs x T v U F 0 G) (hv : v < 1)
    (ph : 0 < h) (pv : 0 ≤ v) (pt : 0 ≤ T)
    (pb : 0 ≤ B) (b : ∀ᵐ q ∂cylinder x T, |G q| ≤ B)
    (m : Integrable W (cylinder x T)) (pw : ∀ q, 0 ≤ W q) (hz : |x 2|+T ≤ R)
    (ig : IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R))
    (j : ∀ t ∈ Icc 0 T, Integrable (plane g x t))
    (cmp : ∀ᵐ q ∂cylinder x T, |U q - W q| ≤ g (q.2,q.1 2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), (1-v) * discrepancy W (x,t) ≤
      (1+v)*((∫ q, W q ∂cylinder x T)/h) + 2*flatCost T R g + h*(volume.real (ball x T)*B) := by
  have a := r.thin_bulk hv ph pv pt pb b m pw hz ig j
    (cmp.mono fun q z => by linarith [(abs_le.mp z).2])
  have l := side_comparison r.mass pw hz ig j (cmp.mono fun q z => by linarith [(abs_le.mp z).1])
  filter_upwards [a,l,ae_restrict_mem measurableSet_Icc] with t at' lt ht
  rw [show discrepancy W (x,t) = side x T W t from (side_eq ht.2).symm]
  linarith only [at',mul_le_mul_of_nonneg_left lt (sub_nonneg.mpr hv.le)]

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
