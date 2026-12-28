/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDriven

/-! # A cubic self-field remainder for a planar column solution -/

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
variable {m t T C e L : ℝ} {J : ℝ × ℝ → Space} {X Y : Space} {W : ℝ → Space}

abbrev RayPoint := (ℝ × ℝ) × Space
abbrev Densities := Fin 6 → ℝ × ℝ → Space → ℝ

def fanRegion (t L : ℝ) : Set RayPoint :=
  {z | z.1 ∈ Ioc 0 t ∧ -z.1 < z.2 ∧ z.2 < z.1} ×ˢ closedBall (0:Space) L

theorem region_meas (t L : ℝ) : MeasurableSet (fanRegion t L) :=
  ((measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))).prod measurableSet_closedBall

private theorem region_in (t L : ℝ) :
    fanRegion t L ⊆ (Icc 0 t ×ˢ Icc (-t) t) ×ˢ closedBall (0:Space) L := by
  rintro ⟨⟨s,x⟩,p⟩ ⟨⟨⟨a,b⟩,l,r⟩,k⟩
  exact ⟨⟨⟨a.le,b⟩,⟨(neg_le_neg b).trans l.le,r.le.trans b⟩⟩,k⟩

theorem region_finite (t L : ℝ) : volume (fanRegion t L) < ⊤ :=
  lt_of_le_of_lt (measure_mono (region_in t L))
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).measure_lt_top

theorem region_le (ht : 0 ≤ t) (L : ℝ) :
    volume.real (fanRegion t L) ≤ 2*t^2 * volume.real (closedBall (0:Space) L) := by
  refine (measureReal_mono (region_in t L)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).measure_lt_top.ne).trans ?_
  rw [Measure.volume_eq_prod,measureReal_prod_prod,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc,Real.volume_real_Icc,sub_zero,max_eq_left ht,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

/-- Actual local Lorentz contribution to the velocity moment for one
species, before applying the square of its charge. -/
def forceTerm (m : ℝ) (W : ℝ → Space) (J : ℝ × ℝ → Space)
    (g : ℝ × ℝ → Space → ℝ) (z : RayPoint) :=
  g z.1 z.2 * response m (Line.electric W J z.1) (Line.magnetic W J z.1) z.2

def freeTerm (m : ℝ) (X Y : Space) (g : ℝ × ℝ → Space → ℝ) (z : RayPoint) :=
  g z.1 z.2 * response m (fanE X Y) (fanB X Y) z.2

def fanCost (m : ℝ) (X Y : Space) := (‖fanE X Y‖ + ‖fanB X Y‖)/m

theorem free_int {g : Densities} (b : PhaseBox C g) (i : Fin 6) (hm : 0 < m)
    (X Y : Space) (t L : ℝ) :
    IntegrableOn (freeTerm m X Y (g i)) (fanRegion t L) := by
  have dv := (V_smooth hm).continuous_fderiv (by simp)
  have v := (V_smooth hm).continuous
  have c : Continuous (fun z : RayPoint => response m (fanE X Y) (fanB X Y) z.2) := by
    unfold response
    simp_rw [← crossBilinear_apply]
    fun_prop
  refine IntegrableOn.of_bound (region_finite t L)
    (((b i).1.mul c.measurable).aestronglyMeasurable) (C * fanCost m X Y) ?_
  filter_upwards with z
  obtain ⟨l,u⟩ := (b i).2 z.1 z.2
  simp only [Real.norm_eq_abs,freeTerm,abs_mul,abs_of_nonneg l]
  exact mul_le_mul u (response_le hm _ _ _) (abs_nonneg _) (l.trans u)

def cubicCost (C e L m : ℝ) :=
  (C * (4 * currentCeiling e C L / m)) * (2 * volume.real (closedBall (0:Space) L))

/-- Keeping the nonlinear phase density and replacing only the fields
by the undriven Riemann fan incurs at most a cubic error. -/
theorem cubic {g : Densities} (b : PhaseBox C g) (i : Fin 6)
    (e L : ℝ) (hm : 0 < m) (ht : 0 ≤ t)
    (h : ∀ y, W y = if y < 0 then X else Y) :
    let A := forceTerm m W (Kinetic.current e L g) (g i)
    let B := freeTerm m X Y (g i)
    IntegrableOn A (fanRegion t L) ∧
    |(∫ z in fanRegion t L, A z) - ∫ z in fanRegion t L, B z| ≤
      cubicCost C e L m * t^3 := by
  intro A B
  let J := Kinetic.current e L g
  let D := fun z : RayPoint => g i z.1 z.2 * feedback m J z.1 z.2
  let R := C * (4*currentCeiling e C L*t/m)
  have j := current_box b e L
  have p : 0 ≤ C := ((b i).2 0 0).1.trans ((b i).2 0 0).2
  have d (z : RayPoint) (hz : z ∈ fanRegion t L) : ‖D z‖ ≤ R := by
    obtain ⟨l,u⟩ := (b i).2 z.1 z.2
    rw [Real.norm_eq_abs,show D z = _ from rfl,abs_mul,abs_of_nonneg l]
    refine mul_le_mul u ((j.response_bound hm hz.1.1.1.le z.1.2 z.2).trans ?_) (abs_nonneg _) p
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz.1.1.2
      (mul_nonneg (by norm_num) j.pos)) hm.le
  have id : IntegrableOn D (fanRegion t L) := IntegrableOn.of_bound (region_finite t L)
    (((b i).1.mul (j.feedback_meas hm)).aestronglyMeasurable) R
    ((ae_restrict_mem (region_meas t L)).mono d)
  have ib : IntegrableOn B (fanRegion t L) := free_int b i hm X Y t L
  have ae : A =ᵐ[volume.restrict (fanRegion t L)] B + D := by
    filter_upwards [ae_restrict_mem (region_meas t L)] with z hz
    unfold A B D forceTerm freeTerm
    rw [actual_fan hz.1.2.1 hz.1.2.2 h,mul_add]
    rfl
  refine ⟨(ib.add id).congr ae.symm,?_⟩
  rw [integral_congr_ae ae,integral_add' ib id,add_sub_cancel_left,← Real.norm_eq_abs]
  have cr : 0 ≤ R := mul_nonneg p (div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) j.pos) ht) hm.le)
  apply (norm_setIntegral_le_of_norm_le_const (region_finite t L) d).trans
  apply (mul_le_mul_of_nonneg_left (region_le ht L) cr).trans
  unfold R cubicCost
  exact le_of_eq (by ring)

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
