/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossFamily

/-! # A common absolute transport bound per unit surface area -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

def area (X : Angle → Space) := ∫ q in angles, ‖normal X q‖

def weight (i : Fin 4) (w : Space → ℝ) (z : ℝ × Space) :=
  |density x i z| * (|w z.2| * SI.light)

def load (i : Fin 4) (w : Space → ℝ) :=
  ∫ z in I ×ˢ (univ : Set Space), weight x i w z

theorem load_pos (i : Fin 4) (w : Space → ℝ) : 0 ≤ load x i w := by
  apply integral_nonneg
  intro z
  have p := light_pos
  unfold weight
  positivity

theorem weight_integrable (i : Fin 4) {w : Space → ℝ} (h : Continuous w) :
    Integrable (weight x i w) volume := by
  have c : Continuous (weight x i w) :=
    (density_cont x i).abs.mul ((h.comp continuous_snd).abs.mul continuous_const)
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (density_support x i).isCompact
  intro z hz
  rw [weight,image_eq_zero_of_notMem_tsupport hz,abs_zero,zero_mul]

theorem area_bound {X : Angle → Space} (c : ContDiff ℝ 2 X) (i : Fin 4)
    {w : Space → ℝ} (h : Continuous w) :
    amount x X i w I ≤ area X * load x i w := by
  let Z := I ×ˢ (univ : Set Space)
  have d : IntegrableOn (fun q => ‖normal X q‖) angles :=
    ((normal_cont c).norm.continuousOn.integrableOn_compact
      (show IsCompact angularCell from isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e : IntegrableOn (weight x i w) Z := (weight_integrable x i h).integrableOn
  have f := integrable x X i w c h (J:=I) measurableSet_Icc
  rw [IntegrableOn,window,Measure.volume_eq_prod,← Measure.prod_restrict] at f
  rw [amount,window,Measure.volume_eq_prod,← Measure.prod_restrict,area,load]
  have k := Integrable.mul_prod d e
  refine (integral_mono f k ?_).trans_eq ?_
  · intro s
    change integrand x X i w s ≤ ‖normal X s.1‖ * weight x i w s.2
    rw [integrand,weight]
    have u := (abs_real_inner_le_norm (SI.speed i s.2.2) (normal X s.1)).trans
      (mul_le_mul_of_nonneg_right (SI.speed_le _ _) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (abs_nonneg _))
      (abs_nonneg _)).trans_eq ?_
    ring
  rw [integral_prod _ k]
  simp only [integral_const_mul,integral_mul_const,Z]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
