/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxShift

/-! # A fixed density paired with a moving spatial test -/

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

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

theorem tangent_deriv (c : ContDiff ℝ ∞ g) (h : HasCompactSupport g)
    (k : IsCompact B) {d : Space → ℝ} (m : Measurable d)
    (l : ∀ᵐ x ∂volume.restrict B, ‖d x‖ ≤ M) (u : ℝ) :
    HasDerivAt (fun y => ∫ x in B, shift g T v y x * d x)
      (-(∫ x in B, tangent g T v u x * d x)) u := by
  obtain ⟨P,hp⟩ := (h.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by simp))
  let f := fun y x => shift g T v y x * d x
  let f' := fun y x => -(tangent g T v y x * d x)
  have i (y) := (shift_smooth (T:=T) (v:=v) (r:=y) c).continuous
  have j := (tangent_smooth (T:=T) (v:=v) (r:=u) c).continuous
  rw [← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=f') (x₀:=u) (μ:=volume.restrict B) univ_mem
    (.of_forall fun y => ((i y).measurable.mul m).aestronglyMeasurable)
    (((i u).continuousOn.integrableOn_compact k).mul_bdd m.aestronglyMeasurable l)
    (j.measurable.mul m).neg.aestronglyMeasurable ?_
    (integrableOn_const (C:=P*‖v‖*M) k.measure_lt_top.ne) ?_).2
  · filter_upwards [l] with x q y _
    dsimp only [f']
    rw [norm_neg,norm_mul]
    apply mul_le_mul _ q (norm_nonneg _)
    · exact mul_nonneg ((norm_nonneg _).trans (hp 0)) (norm_nonneg _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _))
  filter_upwards with x y _
  have e := (shift_deriv (T:=T) (v:=v) c x y).mul_const (d x)
  rw [neg_mul] at e
  exact e

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
