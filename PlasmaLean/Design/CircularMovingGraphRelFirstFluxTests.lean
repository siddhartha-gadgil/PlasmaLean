/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxUniform

/-! # Cumulative balance at a compactly supported test -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {t : ℝ}

theorem local_test (s : tsupport g ⊆ B) :
    testMass g ρ t = ∫ x in B, g x * ρ t x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x k => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@s x) k),zero_mul])).symm

theorem source_test (p : Balance W H M ρ S J) (c : Continuous g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) :
    IntervalIntegrable (testMass g S) volume 0 H := by
  have m : StronglyMeasurable (testMass g S) :=
    StronglyMeasurable.integral_prod_right
      ((c.measurable.comp measurable_snd).mul p.measurable).stronglyMeasurable
  have i : Integrable g volume := c.integrable_of_hasCompactSupport k
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable
    ((∫ x, ‖g x‖) * M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := uIoc_subset_uIcc ht
  rw [uIcc_of_le p.duration] at h
  rw [local_test s,← integral_mul_const]
  refine le_trans (norm_integral_le_of_norm_le ((i.norm.mul_const M).integrableOn) ?_)
    (setIntegral_le_integral (i.norm.mul_const M)
      (ae_of_all _ fun x => mul_nonneg (norm_nonneg _) p.pos))
  filter_upwards [p.source t h] with x a
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

theorem fixed_test (p : Balance W H M ρ S J) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ W) : ContinuousOn (testMass g ρ) (Icc 0 H) := by
  obtain ⟨i,e⟩ := p.weak g c k s
  have j := source_test p c.continuous k s
  have v := (intervalIntegral.continuousOn_primitive_interval' j left_mem_uIcc).add
    (intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc)
  rw [uIcc_of_le p.duration] at v
  apply (v.add (continuousOn_const (c:=testMass g ρ 0))).congr
  intro u h
  exact (sub_eq_iff_eq_add.mp (e 0 ⟨le_rfl,p.duration⟩ u h))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
