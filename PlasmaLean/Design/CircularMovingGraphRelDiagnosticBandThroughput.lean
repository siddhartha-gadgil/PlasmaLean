/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandConversion

/-! # A detector with a guaranteed response on an interior interval -/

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

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


open Drag

/-- Lower efficiency on a true energy interval. The response may
have tails of arbitrary shape. -/
structure Throughput (l h u : ℝ) (q : ℝ → ℝ) : Prop where
  meas : Measurable q
  limits : ∀ e, q e ∈ Icc 0 1
  pos : 0 < u
  pass : ∀ e ∈ Ioc l h, u ≤ q e

def accepted (t : ℝ) (q E g : ℝ → ℝ) : ℝ :=
  ∫ v in Ico 0 t, g v * q (E v)

variable {t l h u : ℝ} {q : ℝ → ℝ} (r : Throughput l h u q)

include r

theorem Throughput.accepted_int {g E : ℝ → ℝ} (j : History g t) (m : Measurable E) :
    IntegrableOn (fun v => g v * q (E v)) (Ico 0 t) := by
  apply j.finite.mul_bdd (r.meas.comp m).aestronglyMeasurable (c:=1)
  filter_upwards with v
  change ‖q (E v)‖ ≤ 1
  rw [Real.norm_of_nonneg (r.limits _).1]
  exact (r.limits _).2

theorem Throughput.accepted_lower {g E : ℝ → ℝ} (j : History g t) (m : Measurable E) :
    u * (Drag.count t l E g - Drag.count t h E g) ≤ accepted t q E g := by
  have a := j.finite_channel (y:=l) m
  have b := j.finite_channel (y:=h) m
  rw [Drag.count,Drag.count,← integral_sub a b,← integral_const_mul]
  apply integral_mono_ae ((a.sub b).const_mul _) (r.accepted_int j m)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have p := (j.pos v hv).le
  have d := mul_nonneg p (r.limits (E v)).1
  change u * (Drag.channel l E g v - Drag.channel h E g v) ≤ g v * q (E v)
  rcases lt_or_ge l (E v) with hl|hl
  · rw [channel_inside hl]
    rcases lt_or_ge h (E v) with hh|hh
    · rw [channel_inside hh,sub_self,mul_zero]
      exact d
    rw [channel_outside hh,sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (r.pass _ ⟨hl,hh⟩) p
  rw [channel_outside hl,zero_sub,mul_neg]
  exact (neg_nonpos.mpr (mul_nonneg r.pos.le (j.nn h E hv))).trans d

theorem Throughput.accepted_bound {g E : ℝ → ℝ} (j : History g t)
    (b : ∀ v ∈ Ico 0 t, g v ≤ 1) : ‖accepted t q E g‖ ≤ volume.real (Ico 0 t) := by
  refine (norm_integral_le_of_norm_le_const (C:=1) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    rw [norm_mul,Real.norm_of_nonneg (j.pos v hv).le,Real.norm_of_nonneg (r.limits _).1]
    exact (mul_le_of_le_one_right (j.pos v hv).le (r.limits _).2).trans (b v hv)
  rw [measureReal_def,Measure.restrict_apply_univ,one_mul]
  exact le_rfl

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
