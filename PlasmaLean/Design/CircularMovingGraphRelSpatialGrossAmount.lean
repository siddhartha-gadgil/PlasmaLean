/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTrace

/-! # Absolute transport before angular, time or momentum averaging -/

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

variable (X : Angle → Space) (i : Fin 4) (w : Space → ℝ)

/-- The angular and momentum weights are inside the absolute value.
The compact extension in time is used only on the ten-second interval. -/
def integrand (s : Sample) :=
  |density x i s.2| * (|w s.2.2| * |⟪SI.speed i s.2.2,normal X s.1⟫|)

def window (J : Set ℝ) : Set Sample := angles ×ˢ (J ×ˢ univ)

/-- Number for unit weight, joules for kinetic weight. Both incoming
and outgoing particles are counted with positive sign. -/
def amount (J : Set ℝ) := ∫ s in window J, integrand x X i w s

theorem nonneg (s : Sample) : 0 ≤ integrand x X i w s := by
  unfold integrand
  positivity

theorem continuous (c : ContDiff ℝ 2 X) (h : Continuous w) :
    Continuous (integrand x X i w) :=
  ((density_cont x i).comp continuous_snd).abs.mul
    ((h.comp (continuous_snd.comp continuous_snd)).abs.mul
      ((((SI.speed_smooth i).continuous.comp (continuous_snd.comp continuous_snd)).inner
        ((normal_cont c).comp continuous_fst)).abs))

theorem integrable (c : ContDiff ℝ 2 X) (h : Continuous w)
    {J : Set ℝ} (m : MeasurableSet J) : IntegrableOn (integrand x X i w) (window J) := by
  let K := angularCell ×ˢ tsupport (density x i)
  have k : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (density_support x i).isCompact
  have e := (continuous x X i w c h).continuousOn.integrableOn_compact (μ:=volume) k
  have b : MeasurableSet (window J) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).prod (m.prod MeasurableSet.univ)
  apply (((integrable_indicator_iff k.measurableSet).mpr e).integrableOn).congr
  filter_upwards [ae_restrict_mem b] with s hs
  by_cases p : s.2 ∈ tsupport (density x i)
  · exact indicator_of_mem (show s ∈ K from
      ⟨⟨Ioc_subset_Icc_self hs.1.1,Ioc_subset_Icc_self hs.1.2⟩,p⟩) _
  rw [indicator_of_notMem (show s ∉ K from fun y => p y.2),integrand,
    image_eq_zero_of_notMem_tsupport p,abs_zero,zero_mul]

theorem amount_nonneg (J : Set ℝ) : 0 ≤ amount x X i w J :=
  integral_nonneg (nonneg x X i w)

theorem amount_le (c : ContDiff ℝ 2 X) (h : Continuous w) {J : Set ℝ} (sub : J ⊆ I) :
    amount x X i w J ≤ amount x X i w I := by
  exact setIntegral_mono_set (integrable x X i w c h measurableSet_Icc)
    (ae_of_all _ (nonneg x X i w)) (Eventually.of_forall
      (Set.prod_mono Subset.rfl (Set.prod_mono sub Subset.rfl)))

theorem amount_scale (D : ℝ) (J : Set ℝ) :
    amount x (D • X) i w J = D^2 * amount x X i w J := by
  rw [amount,amount,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [integrand,integrand,normal_scale,real_inner_smul_right,abs_mul,
    abs_of_nonneg (sq_nonneg D)]
  ring

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
